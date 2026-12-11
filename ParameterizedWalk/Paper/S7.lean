import ParameterizedWalk.Paper.S1Walk
import ParameterizedWalk.Revised.S7Comparison
import ParameterizedWalk.Revised.S7Boundary
import ParameterizedWalk.Revised.S7Coupling
import ParameterizedWalk.Revised.FullSupport

/-!
# The numbered entries of §7 of the revised paper (packet PW2-M3)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §7, PDF pp. 45–49. Rulings W30–W38.

The setting of §7 (PDF p. 45): "bounded domains `U ⋐ V ⋐ D` with `U` Lipschitz", "an admissible measure `µ` on `D`", "a
sequence of tiling graphs `{(V_n, E_n)}` covering `D` with zero perimeter at `∞` for all `n` and mesh size going to zero",
and "the tuple `(µ, {(V_n, E_n)})` satisfies one of the conditions laid out in Theorems 1.8, 1.9 and 1.11"
(`Section7Conditions`). `X̃^{n,z}` is the walk reflected off `∞` on the graph of §1.4, `(V̄_n[V], Ē_n[V])`, started from
`z^n`, `X^{n,z}` its linear interpolation, and `X^z` the time change of speed-2 Brownian motion from `z` by the PCAF of `µ`.
The Lean setting is the one of `theorem_1_11` and `theorem_1_8_of_isAdmissible` (packets PW2-M1, PW2-M2). The PCAF of `µ`
is every `A` with `IsRevuzPCAF D µ A`; its full support is derived from admissibility, not assumed (ruling W39, packet
PW2-FX1: `Revised.Domains.hasFullSupport`).

* `theorem_7_1_of_isAdmissible`: Theorem 7.1 with "`µ` admissible" read as the frozen `IsAdmissible` (rulings W38, W39;
  `theorem_7_1`, with the printed Definition 1.3, is track T7, as `theorem_1_8`): one family of couplings with (7.1) for
  every `ε > 0`;
* `lemma_7_2`, `lemma_7_3`: the deterministic comparisons (7.3), (7.6);
* `lemma_7_4`: the oscillation of Brownian motion near `∂U`, (7.7);
* `remark_7_5_of_isAdmissible`: Remark 7.5 with "`µ` admissible" read as the frozen `IsAdmissible` (the printed form
  `remark_7_5`, with Definition 1.3, is in `Paper/S1Printed.lean`, track T7): continuous extension at the `∞`-times,
  `C([0, ∞), ℝ^d)`-valued stopped walks, and uniform convergence in the Lévy–Prokhorov metric from (7.1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## The setting of §7 -/

/-- **The conditions of §7** (revised paper, PDF p. 45): "the tuple `(µ, {(V_n, E_n)}_{n≥1})` satisfies one of the conditions
laid out in Theorems 1.8, 1.9 and 1.11", i.e.
* Theorem 1.8: each `G_n` is finite and (1) `d = 2` and `µ = λ_d`, or (2) the volume condition holds and `µ = λ_d`, or
  (3) the shape condition holds;
* Theorem 1.9: `µ = λ_d` and either `d = 2`, or the shape condition holds and the singular set of `G_n` is totally
  disconnected for all `n`;
* Theorem 1.11: the shape condition holds and `µ = λ_d`.
`λ_d` is Lebesgue measure restricted to `D` (§1.4, "restricting `λ_d` to `D`"); the shape and volume conditions are the
printed Definitions 1.6, 1.7, and the singular set is the printed (1.9). -/
def Section7Conditions (G : ℕ → OrthogonalTiling d) (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ((∀ n, Finite (G n).V) ∧
      ((d = 2 ∧ μ = volume.restrict D) ∨ (definition_1_7 G ∧ μ = volume.restrict D) ∨ definition_1_6 G)) ∨
    (μ = volume.restrict D ∧
      (d = 2 ∨ (definition_1_6 G ∧ ∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n))))) ∨
    (definition_1_6 G ∧ μ = volume.restrict D)

/-- The conditions of §7 give the case split of `CouplingHypotheses` (blueprint W4: (A) `µ = λ_D` with `d = 2`, finite
tilings with the volume condition, or the shape condition; (B) finite tilings with the shape condition). -/
theorem section7Conditions_case {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)} {μ : Measure (Euc d)}
    (h : Section7Conditions G D μ) (hd1 : 1 ≤ d) (hG : IsTilingSequenceFor G D) :
    (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G) := by
  rcases h with ⟨hfin, ⟨h2, hL⟩ | ⟨hV, hL⟩ | hsh⟩ | ⟨hL, h2 | ⟨hsh, -⟩⟩ | ⟨hsh, hL⟩
  · exact Or.inl ⟨hL, Or.inl h2⟩
  · exact Or.inl ⟨hL, Or.inr (Or.inl ⟨hfin, (definition_1_7_iff hd1 hG.mesh hG.bounded).1 hV⟩)⟩
  · exact Or.inr ⟨hfin, (definition_1_6_iff hG.bounded).1 hsh⟩
  · exact Or.inl ⟨hL, Or.inl h2⟩
  · exact Or.inl ⟨hL, Or.inr (Or.inr ((definition_1_6_iff hG.bounded).1 hsh))⟩
  · exact Or.inl ⟨hL, Or.inr (Or.inr ((definition_1_6_iff hG.bounded).1 hsh))⟩

/-! ## Theorem 7.1 -/

/-- **Theorem 7.1**, with "`µ` admissible" read as the frozen `IsAdmissible`. Revised paper, PDF p. 45.
Printed: in the setting of §7, there exists a family of couplings `{(Y^{n,z}, Ŷ^{n,z})}_{n≥1, z∈U}` such that
`Y^{n,z} =d X^{n,z}`, `Ŷ^{n,z} =d X^z` and for all `ε > 0`,
`lim_{n→∞} sup_{z∈U} P[sup_{t≥0, Y^{n,z}_{t∧τ^n_U} ≠ ∞} |Y^{n,z}_{t∧τ^n_U} - Ŷ^{n,z}_{t∧τ_U}| > ε] = 0` (7.1).
Lean: encoding, in the setting of `theorem_1_11` and `theorem_1_8_of_isAdmissible`: the domains `U ⋐ V ⋐ D`
(`Revised.Domains`), the tilings `IsTilingSequenceFor` (covering `D` with zero perimeter at `∞`, bounded as in §1.4, mesh
`→ 0`), the conditions of Theorems 1.8, 1.9, 1.11 in printed form (`Section7Conditions`); "`µ` admissible" read as the frozen
`IsAdmissible` (rulings W38, W39, as in `theorem_1_8_of_isAdmissible`; `theorem_7_1`, with the printed Definition 1.3, is
track T7: it follows from this variant once bridge B1 gives `IsAdmissible`); `X̃^{n,z}` is the walk reflected off `∞` on
`(V̄_n[V], Ē_n[V])` with rate `π(v)/µ(P_v)` (`IsParamWalk (G n) _ V µ`), "the" walk read as every walk family (its law is
unique, Proposition 2.17), and walk families exist after discarding finitely many tilings (first conjunct); `z^n` is
`Revised.startRule` for arbitrary enumerations `e n`; `X^z` is the speed-2 Brownian motion time-changed by "the PCAF of `µ`",
read as every `A` with `IsRevuzPCAF D µ A` (unique up to indistinguishability, `IsRevuzPCAF.ae_eq_measurePCAF`), whose full
support is derived from `IsAdmissible`, not assumed (ruling W39: `Revised.Domains.hasFullSupport`). The family of couplings
is `Q n z`, a probability measure on `Ω_n × BrownianPath` whose marginals are the law of the walk from `z^n` and the Wiener
law, for all large `n` and all `z ∈ U` ("after discarding finitely many tilings"), chosen before `ε`; `Y^{n,z}` is the
(unmodified) interpolation of the walk
coordinate (`interpolatedPosition`, so `Y^{n,z} =d X^{n,z}`), `τ^n_U` its exit time `inf{t : X^n_t ∉ U ∪ {∞}}`
(`interpolatedExitTime`), the index set `Y^{n,z}_{t∧τ^n_U} ≠ ∞` is `(𝓧 n).X (t ∧ τ^n_U) ≠ none`, and `Ŷ^{n,z}_{t∧τ_U}` is the
stopped time change of the Brownian coordinate (`targetPath`, so `Ŷ^{n,z} =d X^z`); the probability of the (possibly
non-measurable) event is its outer measure (ruling W19); the limit is taken in `ℝ≥0∞`.
Proof: the couplings of `Revised.eventually_exists_coupling` (PW2-M2: `theorem71_of_prop62 prop62Input_holds` on an outer
graph, Theorem 7.D(c) `exists_coupling_refGraph_of_outer`, Lemma 2.22 `Revised.exists_coupling_outer_of_coupling`, boundary
starts `Revised.exists_coupling_of_start_notMem`) and the diagonal argument `Revised.exists_couplingFamily`
(`exists_tendsto_atTop_eventually`); walk existence `CouplingHypotheses.exists_walkFamily`; full support of `A`:
`Revised.Domains.hasFullSupport`. -/
theorem theorem_7_1_of_isAdmissible {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {μ : Measure (Euc d)}
    (hμ : IsAdmissible D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D)
    (hcond : Section7Conditions G D μ) (e : (n : ℕ) → (G n).V → ℕ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    (∃ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
        ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V μ (𝓧 n)) ∧
    ∀ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
      (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V μ (𝓧 n)) →
      ∃ Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d),
        (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
          (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε <
          ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
                (fun v : closedCellsMeeting (G n) V => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
            edist (interpolatedPosition (fun v : closedCellsMeeting (G n) V => (G n).pos v) ((𝓧 n).trajectory p.1)
                (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) V => (G n).pos v) U
                  ((𝓧 n).trajectory p.1))))
              ((targetPath U D A z p.2).path t)}) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hF : HasFullSupport D A := hS.hasFullSupport hμ hA
  have hcase := section7Conditions_case hcond hd1 hG
  have hH : CouplingHypotheses U D μ G A := ⟨hS.standing, hμ, hG, hA, hF, hcase⟩
  refine ⟨hH.exists_walkFamily hS.isOpen_V hS.isConnected_V hS.bounded_V hS.closure_V_subset, fun 𝓧 hw => ?_⟩
  obtain ⟨Q, hQ, hlim⟩ := Revised.exists_couplingFamily hS hμ hG hcase e hA hF 𝓧 hw
  refine ⟨Q, hQ, fun ε hε => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim ε hε) (fun n => zero_le) fun n => ?_
  exact iSup₂_mono fun z _ => measure_mono fun p hp => show ENNReal.ofReal ε ≤ _ from le_of_lt hp

/-- **The hypotheses of Theorem 7.1 are satisfiable** in every dimension `d ≥ 2`, by finite tilings with the shape condition
(the conditions of Theorems 1.8 (3) and 1.11): the balls of `domains_ball`, the cube grids of `NonVacuity/CubeGrid.lean`,
`µ = λ_D` and its PCAF `lebesguePCAF`; the singular sets are empty, hence totally disconnected, so the extra hypothesis of
`remark_7_5_of_isAdmissible` holds too. The conclusions contain the existence of the walk families (and, in
`remark_7_5_of_isAdmissible`, of their continuous versions), so `theorem_7_1_of_isAdmissible` and
`remark_7_5_of_isAdmissible` are not vacuous. -/
theorem theorem_7_1_applies (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (_ : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      Revised.Domains d (ball (0 : Euc d) 1) (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) ∧
      IsAdmissible (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      Section7Conditions G (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      (∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n))) := by
  obtain ⟨G, -, hG, hfin, hshape, -, -, -⟩ := exists_walk_witness (d := d) hd
  have hsh : definition_1_6 G := (definition_1_6_iff hG.bounded).2 hshape
  have hμ := isAdmissible_volume_restrict (d := d) (D := ball (0 : Euc d) 2) isOpen_ball
  have hA := isRevuzPCAF_lebesguePCAF (d := d) (D := ball (0 : Euc d) 2) isOpen_ball
  refine ⟨G, hG, domains_ball hd, hμ, Or.inr (Or.inr ⟨hsh, rfl⟩), hA, fun n => ?_⟩
  have := hfin n
  rw [definition_1_1_singularitySet_eq]
  exact isTotallyDisconnected_singularSet_of_finite

/-! ## Lemmas 7.2 and 7.3 -/

/-- **Lemma 7.2**. Revised paper, PDF p. 46.
Printed: let `f : [0, A] → ℝ^d`, `g : [0, B] → ℝ^d`, `0 = t_0 ≤ … ≤ t_{n+1} = A`, `0 = s_0 ≤ … ≤ s_{n+1} = B` with
`max{|s_i - t_i| : 0 ≤ i ≤ n+1} ≤ ½ min(|t_i - t_{i+1}| : 0 ≤ i ≤ n)` (7.2); then `sup_{0≤t≤t_n} |f(t) - g(t)|
≤ sup(|f(t) - f(t_i)| : 0 ≤ i ≤ n-1, t_i ≤ t ≤ t_{i+1}) + max(|f(t_i) - g(s_i)| : 0 ≤ i ≤ n)
+ 2 sup(|g(t) - g(s)| : 0 ≤ i ≤ n, s_i ≤ s, t ≤ s_{i+1})` (7.3).
Lean: literal, with `f`, `g` maps on the subtypes `Icc 0 A`, `Icc 0 B`, the maximum and minimum of (7.2) as `Finset.sup'`,
`Finset.inf'`, distances `edist` (the Euclidean `|x - y|`) and the suprema of (7.3) in `[0, ∞]` (unbounded functions
allowed; an empty supremum, e.g. the first one for `n = 0`, is `0`). Each supremum ranges over the printed index set, as
points of the domains: the left one over `r ∈ [0, t_n]` (a point of both `[0, A]` and `[0, B]`; `t_n ≤ B` follows from
(7.2)), `f(t_i)` is `f r'` with `r' = t_i`, and so on.
Proof: `Revised.lemma72_enorm`, from `norm_sub_le_of_chain` (`Coupling/PathComparison.lean`). -/
theorem lemma_7_2 {A B : ℝ} (f : Icc (0 : ℝ) A → Euc d) (g : Icc (0 : ℝ) B → Euc d) (n : ℕ) (t s : ℕ → ℝ)
    (ht0 : t 0 = 0) (ht : ∀ i ≤ n, t i ≤ t (i + 1)) (htA : t (n + 1) = A)
    (hs0 : s 0 = 0) (hs : ∀ i ≤ n, s i ≤ s (i + 1)) (hsB : s (n + 1) = B)
    (h72 : (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one (fun i => |s i - t i|) ≤
      1 / 2 * (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun i => |t i - t (i + 1)|)) :
    ⨆ (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) B) (_ : (r : ℝ) = r') (_ : (r : ℝ) ≤ t n), edist (f r) (g r') ≤
      (⨆ (i : ℕ) (_ : i + 1 ≤ n) (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) A) (_ : (r' : ℝ) = t i)
          (_ : t i ≤ r ∧ (r : ℝ) ≤ t (i + 1)), edist (f r) (f r')) +
      (⨆ (i : ℕ) (_ : i ≤ n) (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) B) (_ : (r : ℝ) = t i) (_ : (r' : ℝ) = s i),
          edist (f r) (g r')) +
      2 * ⨆ (i : ℕ) (_ : i ≤ n) (r : Icc (0 : ℝ) B) (r' : Icc (0 : ℝ) B) (_ : s i ≤ r ∧ (r : ℝ) ≤ s (i + 1))
          (_ : s i ≤ r' ∧ (r' : ℝ) ≤ s (i + 1)), edist (g r) (g r') :=
  Revised.lemma72_enorm f g n t s ht0 ht htA hs0 hs hsB h72

/-- **Lemma 7.3**. Revised paper, PDF p. 46.
Printed: let `f, g : [0, T] → ℝ^d` and `0 ≤ c ≤ a, b ≤ T`; then
`sup_{0≤t≤T} |f(t ∧ a) - g(t ∧ b)| ≤ sup_{0≤t≤T} |f(t) - g(t)| + sup_{c≤s,t≤T} |f(s) - f(t)|` (7.6).
Lean: literal, with `f`, `g` maps on the subtype `Icc 0 T`; "`0 ≤ c ≤ a, b ≤ T`" is `a, b, c ∈ [0, T]` with `c ≤ a`, `c ≤ b`
(this is equivalent), `t ∧ a` the minimum in `[0, T]`, distances `edist`, the suprema in `[0, ∞]`.
Proof: `Revised.lemma73_enorm` (the triangle inequality at `t ∧ b`; the paper prints no proof). -/
theorem lemma_7_3 {T : ℝ} (f g : Icc (0 : ℝ) T → Euc d) (a b c : Icc (0 : ℝ) T) (hca : c ≤ a) (hcb : c ≤ b) :
    ⨆ t : Icc (0 : ℝ) T, edist (f (min t a)) (g (min t b)) ≤
      (⨆ t : Icc (0 : ℝ) T, edist (f t) (g t)) +
        ⨆ (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) T) (_ : c ≤ s ∧ c ≤ t), edist (f s) (f t) :=
  Revised.lemma73_enorm f g a b c hca hcb

/-! ## Lemma 7.4 -/

/-- **Lemma 7.4**. Revised paper, PDF p. 46.
Printed: for `δ > 0` let `σ^δ = inf{t ≥ 0 : d(B_t, ∂U) ≤ δ}` and `S^δ = inf{t ≥ 0 : B_t ∉ B_δ(U)}`; then for any `ε > 0`,
`lim_{δ→0} sup_{x∈U} P_x[sup{|B_t - B_s| : σ^δ ≤ t, s ≤ S^δ} > ε] = 0` (7.7).
Lean: literal in the setting of §7 for `U` (a bounded Lipschitz domain of `ℝ^d`, `d ≥ 2`; `V`, `D` play no role), with
`P_x` read on the Wiener space: `B = startAt x ω` is the speed-2 Brownian motion from `x` under the Wiener measure (Remark 1.5,
ruling W8), and `P_x[E]` is the Wiener measure of `{ω | B satisfies E}` (outer measure, ruling W19 style); `σ^δ` is `Revised.boundaryApproachTime U δ B` (`∂U = frontier U`),
`S^δ` the first exit time `pathExitTime (thickening δ U) B` of the open `δ`-neighbourhood `B_δ(U)`; the supremum, over `s, t`
with `σ^δ ≤ s, t ≤ S^δ`, is taken in `[0, ∞]`; `δ → 0` is `δ → 0+`.
Proof: `Revised.tendsto_oscillation`, from `uniform_speedTwo_boundary_oscillation` (BouRabeeGwynne
`HasLipschitzBoundary.uniform_brownian_boundary_oscillation`) and `Revised.pathExitTime_innerDomain_le_boundaryApproachTime`
(`σ^δ` is at least the exit time of `{d(·, Uᶜ) > δ}`); `S^δ < ∞` a.s. (`ae_pathExitTime_ne_top`). -/
theorem lemma_7_4 {U : Set (Euc d)} (hd : 2 ≤ d) (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ => ⨆ x ∈ U, euclideanWienerLaw d {ω | ENNReal.ofReal ε <
      ⨆ (t : ℝ≥0) (s : ℝ≥0) (_ : Revised.boundaryApproachTime U δ (startAt x ω) ≤ t ∧
          (t : ℝ≥0∞) ≤ pathExitTime (thickening δ U) (startAt x ω) ∧
          Revised.boundaryApproachTime U δ (startAt x ω) ≤ s ∧ (s : ℝ≥0∞) ≤ pathExitTime (thickening δ U) (startAt x ω)),
        edist (startAt x ω t) (startAt x ω s)}) (𝓝[>] 0) (𝓝 0) :=
  Revised.tendsto_oscillation (by omega) hU hUb hε

/-! ## Remark 7.5 -/

/-- **Remark 7.5**, with "`µ` admissible" read as the frozen `IsAdmissible` (rulings W38, W39; the printed form, with
Definition 1.3, is `remark_7_5` in `Paper/S1Printed.lean`, track T7). Revised paper, PDF p. 49.
Printed: "if for all large enough `n` the set of singular points of the tiling is totally disconnected, then to each infinite
time of the random walk we can associate a point of `ℝ^d`. When we do this (if we linearly interpolate rather than have the
discrete-time walks `X^n` jump between states), we find that `X^n_{t∧τ^n_U}` is a `C([0, ∞), ℝ^d)`-valued random variable for
each such `n` and hence we can turn the convergence in (7.1) into uniform convergence in the Lévy–Prokhorov Metric."
Lean: encoding, in the setting of `theorem_7_1_of_isAdmissible` ("`µ` admissible" read as the frozen `IsAdmissible`, ruling
W38; the PCAF is every `A` with `IsRevuzPCAF D µ A`, its full support derived, not assumed: ruling W39,
`Revised.Domains.hasFullSupport`), with the hypothesis "for all large `n` the singular set `X_n` is totally disconnected", as
the conjunction of its claims:
(i) for every `n` with `X_n` totally disconnected, every walk on `(V̄_n[V], Ē_n[V])` from every vertex has a continuous version
of its interpolation (`IsInterpolatedWalkVersion`: a point of `ℝ^d` at each `∞`-time, linear interpolation between states);
(ii) for every `n` and every such version `Y`, `X^n_{t∧τ^n_U}` (`Y` stopped at its exit time from `U`, the printed `τ^n_U`
after the redefinition) is an a.e.-measurable `C([0, ∞), ℝ^d)`-valued map (`C(ℝ≥0, Euc d)` with BouRabeeGwynne's Borel σ-algebra of the
compact-open topology, i.e. of local uniform convergence); for all large `n` it also lies a.s. in the space `C_∞` of paths with a limit at `∞`, measurably
(`Revised.PathInf`, the space of the uniform metric of §1.4);
(iii) "the convergence in (7.1)" (couplings `Q` of the walks with the Wiener law, for all large `n`, satisfying (7.1) for
every `ε > 0`, as in `theorem_7_1_of_isAdmissible`) together with continuous versions `Y n v` from the printed starts gives
uniform convergence in the Lévy–Prokhorov metric: `lim_n sup_{z ∈ U} d^Pr(µ^{n,z}, µ^z) = 0` for the uniform metric on `C_∞`
(`Revised.PathInf.prokhorovDist`; `µ^{n,z} = Revised.stoppedLaw`, `µ^z = Revised.targetLawInf`);
(iv) consequently the conclusion of Theorems 1.8, 1.9 holds in its "every version" form (`Revised.UniformConvergenceInf`).
(7.1) alone gives no control of `X` after `τ^n_U` when the walk leaves `U` at an `∞`-time; (iii) uses in addition the boundary
regularity of `X` (Lemma 7.4, `Revised.exists_targetGood`), a property of `X` alone, so no hypothesis is added (as for
Remark 1.12, PW2-M2).
Proof: (i) `IsParamWalk.exists_isInterpolatedWalkVersion` (W2 Proposition 3.15); (ii) `aemeasurable_of_interpolatesOn`,
`measurable_stoppedPath`, `Revised.walkPath_inf`; (iii) `Revised.tendsto_prokhorovDist_of_coupling`; (iv)
`Revised.uniformConvergenceInf_of_versions`; the full support of `A` used in (iii), (iv): `Revised.Domains.hasFullSupport`. -/
theorem remark_7_5_of_isAdmissible {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {μ : Measure (Euc d)}
    (hμ : IsAdmissible D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D)
    (hcond : Section7Conditions G D μ) (e : (n : ℕ) → (G n).V → ℕ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hX : ∀ᶠ n in atTop, IsTotallyDisconnected (definition_1_1_singularitySet (G n))) :
    (∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n)) →
      ∀ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V), IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 →
        ∀ v, ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y) ∧
    (∀ n (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (v : closedCellsMeeting (G n) V)
        (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y →
      AEMeasurable (fun ω => (stoppedPath U (Y ω)).path) (𝓧.P v)) ∧
    (∀ᶠ n in atTop, ∀ (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (v : closedCellsMeeting (G n) V)
        (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y →
      (∀ᵐ ω ∂𝓧.P v, ∃ L, Tendsto (stoppedPath U (Y ω)).path atTop (𝓝 L)) ∧
        AEMeasurable (fun ω => Revised.PathInf.ofPath (stoppedPath U (Y ω)).path) (𝓧.P v)) ∧
    (∀ (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V))
        (Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d)),
      (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
        (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε <
        ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
              (fun v : closedCellsMeeting (G n) V => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
          edist (interpolatedPosition (fun v : closedCellsMeeting (G n) V => (G n).pos v) ((𝓧 n).trajectory p.1)
              (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) V => (G n).pos v) U
                ((𝓧 n).trajectory p.1))))
            ((targetPath U D A z p.2).path t)}) atTop (𝓝 0)) →
      ∀ Y : (n : ℕ) → closedCellsMeeting (G n) V → (𝓧 n).Ω → C(ℝ≥0, Euc d),
        (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
          IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v (𝓧 n) (Y n v)) →
        Tendsto (fun n => ⨆ z ∈ U, ⨆ v ∈ {v | Revised.startRule (G n) V (e n) z = some v},
          Revised.PathInf.prokhorovDist (Revised.stoppedLaw ((𝓧 n).P v) U (Y n v)) (Revised.targetLawInf U D A z))
          atTop (𝓝 0)) ∧
    Revised.UniformConvergenceInf G hG.locallyFinite V μ U D A e := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hUo := hS.isOpen_U
  have hF : HasFullSupport D A := hS.hasFullSupport hμ hA
  have hcase := section7Conditions_case hcond hd1 hG
  -- (i) continuous versions
  have hi : ∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n)) →
      ∀ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V), IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 →
        ∀ v, ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y :=
    fun n hXn 𝓧 hw v => hw.exists_isInterpolatedWalkVersion (Revised.connected_refGraph_V hS hG n) (hG.bounded n)
      (by rwa [definition_1_1_singularitySet_eq] at hXn) v
  refine ⟨hi, fun n 𝓧 v Y hY => ?_, ?_, fun 𝓧 Q hQ h71 Y hY => ?_, ?_⟩
  · -- (ii) the stopped version is a `C([0, ∞), ℝ^d)`-valued random variable
    exact (PathSpace.measurable_path.comp (measurable_stoppedPath hUo)).comp_aemeasurable
      (aemeasurable_of_interpolatesOn (𝓧.P v) (fun w : closedCellsMeeting (G n) V => (G n).pos w) 𝓧.X 𝓧.measurable_X Y
        ((hY.walk.ae_isRegularTrajectory (Revised.connected_refGraph_V hS hG n) v).and hY.interpolates))
  · -- (ii) it lies in `C_∞` for all large `n`
    filter_upwards [Revised.eventually_exists_pos_notMem hS hG] with n hn 𝓧 v Y hY
    exact Revised.walkPath_inf hUo hY (Revised.connected_refGraph_V hS hG n) hn
  · -- (iii) from (7.1) to the Lévy–Prokhorov metric of the uniform metric
    have h119 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε ≤
        stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U ((𝓧 n).trajectory p.1)
          (targetPath U D A z p.2).path}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h71 (ε / 2) (by positivity))
        (fun n => zero_le) fun n => iSup₂_mono fun z _ => measure_mono fun p hp => ?_
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)) hp
    exact (Revised.tendsto_prokhorovDist_of_coupling hS hG e hA hF 𝓧 Q hQ h119 Y hY).2
  · -- (iv) the uniform convergence for every version
    refine Revised.uniformConvergenceInf_of_versions hS hμ hG hcase e hA hF ?_
    filter_upwards [hX] with n hXn z _ v _ 𝓧 hw
    exact hi n hXn 𝓧 hw v

end ParameterizedWalk.Paper
