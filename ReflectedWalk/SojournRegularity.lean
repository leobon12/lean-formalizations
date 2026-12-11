import ReflectedWalk.UniquenessLimit

/-!
# What Step 2 of the uniqueness proof really needs, and why `RightContinuousAtInfty` stays
(Gwynne–Sung, arXiv:2506.18827, Section 3.4, pp. 25–26)

`UniquenessLimit.lean` proves Step 2 of the uniqueness argument under the extra hypothesis
`hR : RightContinuousAtInfty P X`, which it uses **only** to produce a jointly measurable
version of `(s, ω) ↦ X_s ω`: `dyadicLimit X` is jointly measurable for free
(`measurable_uncurry_dyadicLimit`), and `hR` enters exclusively through
`dyadicLimit_eq_of_rightRegular`, the identification of the version with the process at
*every* time.

This file settles how much of `hR` is really needed, and isolates the exact clause that is.

## 1.  The version is the process at each **fixed** time, from property (i) alone

`ae_dyadicLimit_eq_at`: for every fixed `s`, `∀ᵐ ω ∂P, dyadicLimit X s ω = X s ω`, with no
regularity hypothesis at all — property (i) at `s` already gives a two-sided interval on
which the path is constant, and the dyadic ceilings `2⁻ᵏ⌈2ᵏ s⌉ ↓ s` eventually lie in it
(`dyadicLimit_eq_of_locallyConstant`).  So **`dyadicLimit X` is a modification of `X`**:
`measure_vertexCylinder_dyadicLimit` (equal finite-dimensional distributions) and
`identDistrib_dyadicLimit_trajectory` (equal laws on the cylinder σ-algebra).  The conclusion
of Step 2 transfers across the modification in both directions
(`approximatedAtFixedTimes_dyadicLimit_iff`), so nothing is lost on the way *back*; what fails
is getting Step 2's hypotheses for the version, see §3.

Which of the properties (i)–(vi) the modification inherits:

* **(i) transfers** (`almostEverywhereDefined_dyadicLimit`), with the same `ε`.
* **(v) transfers**, using (ii) for `X` (`recurrent_dyadicLimit`): by (ii) the process sits
  at `z` on a right interval, which contains a dyadic ceiling point.
* **(iv) transfers in principle**: it is a statement about the joint law of `pastPath X t` and
  `shiftedPath X t` on the cylinder event `{X_t = x}`, all of which are measurable for the
  cylinder σ-algebra, so `identDistrib_dyadicLimit_trajectory` carries it.  It is not needed
  below and is not spelled out.
* **(ii) does not transfer** — and that is an outright counterexample, not a gap: §3(b).
* **(iii) and (vi) do not transfer** either, for a different and more basic reason: both are
  stated through `exitTime X z` and `hittingTime X A`, infima over uncountably many times that
  are *not* measurable for the cylinder σ-algebra of a process with no path regularity.
  Equality of laws on cylinders therefore says nothing about them, and a modification gives no
  handle on them.  Since (ii) already fails, there is nothing to gain by pursuing these.

## 2.  `hR` is *not* what Step 2 needs: the honest hypothesis

`PathAlmostEverywhereDefined P X` says: almost surely the path `s ↦ X_s ω` is Borel
measurable and, for every `t`, `{s ≤ t : X_s ω = ∞}` is Lebesgue-null.  This is literally the
sentence the paper's Step 2 uses —

> By Property (i), we have `X̃_s ∈ VG` for Lebesgue-a.e. `s ≥ 0`

— read, as it must be, pathwise.  Everything `UniquenessLimit.lean` extracts from
`hii`/`hR` is this one clause:

* `approximatedAtFixedTimes_of_shiftBound_of_path`: Step 2 from (i) and
  `PathAlmostEverywhereDefined`, with **no** `RightContinuous` and **no**
  `RightContinuousAtInfty`, and without `[SFinite P]`.
* `pathAlmostEverywhereDefined_of_rightContinuous`: (ii) + `hR` ⟹ the clause, so the new
  theorem subsumes `approximatedAtFixedTimes_of_shiftBound`
  (`approximatedAtFixedTimes_of_shiftBound_of_rightContinuous` re-derives it verbatim).
* `pathAlmostEverywhereDefined_of_jointlyMeasurable`: joint measurability + (i) ⟹ the clause,
  by the Fubini of `ae_sojournNone_eq_zero`.  Hence
  `approximatedAtFixedTimes_of_shiftBound_of_jointlyMeasurable`: for a jointly measurable
  process Step 2 needs nothing but property (i).

So inside Step 2, `hR` is removable, in favour of a strictly weaker clause that names the
actual content ("no accumulation of sojourns outside any finite subgraph").  §6 carries this up
to the `ProcessFamily` level, where it is the drop-in replacement for the `hR` of
`theorem16`.

## 3.  Why `hR` nevertheless cannot be dropped from the uniqueness half of Theorem 1.6

The conjecture that `hR` disappears altogether — run the whole argument on the modification
`dyadicLimit X`, which is jointly measurable unconditionally and has the same law, then
transfer back by `IdentDistrib` — fails, for three independent reasons.  They are recorded
here because each of them is a *reason*, not a missing lemma.

**(a) A modification cannot see `ShiftBound`.**  The hypothesis
`ShiftBound Gs P X Xn t` (= (3.33)–(3.34), the output of Step 1) asserts
`Xⁿ_t = X_{t − Rⁿ}` with `Rⁿ ≤ ∫₀ᵗ 1(X_s ∉ G_n) ds`.  Both clauses are about the path of `X`
itself: the process is evaluated at the **random** time `t − Rⁿ`, and the bound is the
sojourn of `X`'s own path.  Fixed-time almost-sure equality gives neither, so
`ShiftBound Gs P X Xn t` does not imply `ShiftBound Gs P (dyadicLimit X) Xn t`.  Step 1 would
have to be re-run on `dyadicLimit X`, and Step 1 (`UniquenessGeneralSide.lean`,
`UniquenessSkeleton.lean`, Lemma 3.10) is irreducibly pathwise: it needs the hitting times of
(3.31) to be stopping times, which uses (ii) **and** `hR` for the process it is applied to.

**(b) `dyadicLimit X` is a function of `X` restricted to the dyadic mesh, and (ii) is not
determined by that restriction.**  `dyadicLimit_congr_on_mesh` and
`dyadicLimit_eq_of_mem_dyadicMesh` say exactly this: the version agrees with `X` at every
dyadic time and depends on nothing else.  (ii) for the version is therefore a statement about
`X|_D`, and (i) + (ii) for `X` do not imply it.  Counterexample (sketch; it is a genuine
counterexample, not a gap): let `U` be uniform on `[0,1]`, `p_k := 2⁻ᵏ⌈2ᵏ U⌉ ↓ U`, and let
`X = y` on a small random interval around each `p_k`, `X = z` on the gaps between
consecutive such intervals, `X_U = ∞`, `X = y` elsewhere; randomising the endpoints by
independent continuous variables makes every fixed time a.s. a point of two-sided local
constancy, so (i) holds, and the intervals are half-open, so (ii) holds for every outcome.
Then `X_{p_k} = y` for all `k`, so `dyadicLimit X` is `y` at `U`, while the `z`-gaps
accumulate at `U` from the right and carry `dyadicLimit X = z`; so (ii) fails for
`dyadicLimit X` at `U`.  (Dyadic times are safe: a dyadic `q` strictly between `p_{k+1}` and
`p_k` is never of the form `2⁻ʲ⌈2ʲ U⌉`, so nothing forces `X = y` there.)  Note that `X` of
course fails `hR` at `U` — which is the point: the failure of `hR` is exactly what the
modification fails to repair.

**(c) Property (i) alone does not imply `PathAlmostEverywhereDefined` — and this is not
provable in ZFC.**  Assume CH and well-order `[0,1] = {ω_α : α < ω₁}` and the time axis
`{s_α : α < ω₁}`.  Fix a fat Cantor set `K ⊆ [0,1]` of measure `≥ 3/4` and put
`B_α := K \ W_α`, where `W_α` is an open set of measure `< 1/4` containing the countable set
`{s_γ : γ < α} ∪ ℚ`; so `B_α` is closed, nowhere dense, disjoint from `ℚ`, of measure
`≥ 1/2`.  Let `P` be Lebesgue measure on `Ω = [0,1]` and `X_s ω_α := ∞` if `s ∈ B_α`, a fixed
vertex otherwise.  For fixed `s = s_γ` the set `{α : s_γ ∈ B_α} ⊆ {α : α ≤ γ}` is countable,
hence null, so each `X_s` is measurable, and off that null set `s ∉ B_α` with `B_α` closed, so
the path is constant on a two-sided neighbourhood: **property (i) holds, and so does property
(ii)** (at a vertex time, `B_α` is closed; at an `∞` time (ii) is vacuous).  Yet
`sojournNone X 1 ω = volume (B_α ∩ [0,1]) ≥ 1/2` for *every* `ω`, so
`PathAlmostEverywhereDefined` fails as badly as possible, and with it `ae_tendsto_sojourn`.
Since `B_α ∩ ℚ = ∅`, the modification `dyadicLimit X` is the *constant* process: perfectly
regular, same law, zero sojourn — and completely useless for the pathwise statement about `X`
that Step 2 consumes.  As the counterexample is consistent with ZFC, no proof of
`ae_tendsto_sojourn` from (i) (+ (ii)) exists; and `hR` is precisely the clause that upgrades
the fixed-time information of (i) to the pathwise information Step 2 needs.

In fact this example refutes more than the provability of the intermediate step: **the
conclusion of Step 2 is false from (i), (ii) and `ShiftBound` alone.**  Take `Gs n := VG` for
every `n`, so that `sojourn Gs X n t ω = sojournNone X t ω`, and put
`Xⁿ_t ω := ∞` for `t = 1` and `Xⁿ_t ω := X_t ω` otherwise — measurable in `ω` for each fixed
`t`, since it is either `X_t` or a constant.  For `t ≠ 1` take `Rⁿ = 0`; for `t = 1` note that
`B_α` is closed, nowhere dense and of measure `v := |B_α| ≥ 1/2`, so `B_α ⊆ [0, 1 − v)` is
impossible (it would force `v ≤ 1 − v`, hence `v = 1/2` and `B_α` of full measure in the
interval `[0,1/2]`, hence — being closed — equal to it, contradicting nowhere density).  So
some `b ∈ B_α` has `b ≥ 1 − v`, and `Rⁿ := 1 − b ≤ v` satisfies `Xⁿ_1 = ∞ = X_{1 − Rⁿ}`:
`ShiftBound` holds at every `t`.  Yet `X_1 ∈ VG` almost surely, so `Xⁿ_1 = X_1` holds on a
null set of outcomes and `ApproximatedAtFixedTimes` fails at `t = 1`.  Hence **any** proof of
Step 2 must use something beyond (i), (ii) and (3.33)–(3.34) — `hR`, or the pathwise clause
`PathAlmostEverywhereDefined` that §2 isolates, or some consequence of (iii)–(vi).

**Conclusion.**  `hR` can be dropped from the Step 2 lemma of `UniquenessLimit.lean`, and
hence from `Theorem16.approximatedBy_of_shiftBound` and the hypothesis list of `theorem16`, in
exchange for `PathAlmostEverywhereDefined` (implied by (ii) + `hR`, and also by joint
measurability + (i)); §6 delivers that replacement as
`approximatedBy_of_shiftBound_of_path`, with the substitution into `theorem16` spelled out.

It cannot be dropped *outright*.  The route of the conjecture — replace `X` by
`dyadicLimit X`, which is jointly measurable unconditionally and has the same law — fails:
`ShiftBound` does not transfer (a), and (ii), which `IsReflectedWalk` demands of any family
`hstep1` is applied to, does not transfer either (b).  And no route using only (i) and (ii) can
work, because by (c) the conclusion of Step 2 is outright *false* under those hypotheses in a
model of CH.  Removing `hR` from Theorem 1.6 therefore requires proving
`PathAlmostEverywhereDefined` for a process satisfying (i)–(vi) — i.e. ruling out sojourn
accumulation using (iii)–(vi) — which is mathematics beyond the paper and is deliberately
**not** attempted here.

There is no `sorry` and no axiom in this file; the counterexamples of §3 are stated in the
prose, not assumed anywhere.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

universe u

namespace ReflectedWalk
namespace Theorem16

variable {V : Type u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {X : ℝ≥0 → Ω → Option V} {P : Measure Ω}

/-! ## 1.  The version is the process at each fixed time, from property (i) alone -/

/-- `[s, s + ε⁺) ⊆ (s − ε, s + ε)` in `[0, ∞)`. -/
private lemma Ico_subset_ball {s : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    Set.Ico s (s + ε.toNNReal) ⊆ Metric.ball s ε := fun u hu => by
  have h1 : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
  have h2 : (u : ℝ) < (s : ℝ) + ε := by
    have h := hu.2
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal ε hε.le] at h
    exact h
  rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
  linarith

omit mΩ in
/-- **The version is the process wherever the path is constant on a right interval.**  If
`X_u ω = X_s ω` for all `u ∈ [s, s + ε)` then `dyadicLimit X s ω = X s ω`: the dyadic ceilings
`2⁻ᵏ⌈2ᵏ s⌉` eventually lie in `[s, s + ε)`.  No hypothesis on the rest of the path, and no
hypothesis that `X_s ω` is a vertex. -/
theorem dyadicLimit_eq_of_forall_Ico {ω : Ω} {s : ℝ≥0} {ε : ℝ≥0} (hε : 0 < ε)
    (h : ∀ u ∈ Set.Ico s (s + ε), X u ω = X s ω) : dyadicLimit X s ω = X s ω := by
  refine option_eq_of_forall_some_iff fun y => ?_
  rw [dyadicLimit_eq_some_iff]
  constructor
  · intro hy
    obtain ⟨k, hk1, hk2⟩ := (hy.and (eventually_dyadicCeil_mem_Ico s hε)).exists
    rw [← h _ hk2]; exact hk1
  · intro hy
    filter_upwards [eventually_dyadicCeil_mem_Ico s hε] with k hk
    rw [h _ hk]; exact hy

omit mΩ in
/-- **The version is the process at a point of two-sided local constancy** — which is exactly
what property (i) provides at each fixed time. -/
theorem dyadicLimit_eq_of_locallyConstant {ω : Ω} {s : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ u ∈ Metric.ball s ε, X u ω = X s ω) : dyadicLimit X s ω = X s ω :=
  dyadicLimit_eq_of_forall_Ico (Real.toNNReal_pos.2 hε) fun u hu =>
    hball u (Ico_subset_ball hε hu)

/-- **The conjecture, proved.**  For each *fixed* time `s`, almost surely
`dyadicLimit X s ω = X s ω`, from property (i) and nothing else — no right continuity, no
`RightContinuousAtInfty`.  Compare `UniquenessLimit.ae_dyadicLimit_eq`, which gets the much
stronger "almost surely, at every time simultaneously" from (ii) together with `hR`. -/
theorem ae_dyadicLimit_eq_at (hi : AlmostEverywhereDefined P X) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, dyadicLimit X s ω = X s ω := by
  filter_upwards [hi s] with ω hω
  obtain ⟨-, ε, hε, hball⟩ := hω
  exact dyadicLimit_eq_of_locallyConstant hε hball

/-! ## 1a.  The version only sees `X` on the dyadic mesh

These two lemmas pin down what information `dyadicLimit X` retains: it equals `X` at every
dyadic time, for every outcome, and it depends on no other value of `X`. -/

omit mΩ in
/-- A dyadic rational of level `k₀` is fixed by every dyadic ceiling of level `≥ k₀`. -/
lemma dyadicCeil_eq_self_of_mem_dyadicMesh {k₀ : ℕ} {q : ℝ≥0} (hq : q ∈ dyadicMesh k₀)
    (j : ℕ) : dyadicCeil (k₀ + j) q = q := by
  obtain ⟨m, hm⟩ := hq
  have hq0 : q = (m : ℝ≥0) / 2 ^ k₀ := hm.symm
  have hq' : q = ((m * 2 ^ j : ℕ) : ℝ≥0) / 2 ^ (k₀ + j) := by
    rw [hq0, eq_comm, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  refine le_antisymm ?_ (le_dyadicCeil _ _)
  rw [hq']
  exact dyadicCeil_le_iff.2 le_rfl

omit mΩ in
/-- **The version agrees with the process at every dyadic time**, for every outcome: there is
no almost-sure clause and no regularity hypothesis here. -/
theorem dyadicLimit_eq_of_mem_dyadicMesh {ω : Ω} {k₀ : ℕ} {q : ℝ≥0} (hq : q ∈ dyadicMesh k₀) :
    dyadicLimit X q ω = X q ω := by
  have hev : ∀ᶠ k in atTop, dyadicCeil k q = q := by
    refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact dyadicCeil_eq_self_of_mem_dyadicMesh hq j
  refine option_eq_of_forall_some_iff fun y => ?_
  rw [dyadicLimit_eq_some_iff]
  constructor
  · intro hy
    obtain ⟨k, hk1, hk2⟩ := (hy.and hev).exists
    rw [← hk2]; exact hk1
  · intro hy
    filter_upwards [hev] with k hk
    rw [hk]; exact hy

omit mΩ in
/-- **The version is a function of the restriction of the process to the dyadic mesh.**  Two
processes agreeing at every dyadic time have the same `dyadicLimit`, at every time.  This is
the precise sense in which passing to `dyadicLimit X` forgets the values of `X` off the mesh —
and with them any pathwise clause, such as (ii) or `RightContinuousAtInfty`, that those values
decide. -/
theorem dyadicLimit_congr_on_mesh {Y : ℝ≥0 → Ω → Option V} {ω : Ω}
    (h : ∀ (k : ℕ) (q : ℝ≥0), q ∈ dyadicMesh k → X q ω = Y q ω) (s : ℝ≥0) :
    dyadicLimit X s ω = dyadicLimit Y s ω := by
  have e : ∀ k, X (dyadicCeil k s) ω = Y (dyadicCeil k s) ω := fun k =>
    h k _ (dyadicCeil_mem k s)
  refine option_eq_of_forall_some_iff fun y => ?_
  rw [dyadicLimit_eq_some_iff, dyadicLimit_eq_some_iff]
  exact ⟨fun hy => hy.mono fun k hk => (e k).symm.trans hk,
    fun hy => hy.mono fun k hk => (e k).trans hk⟩

/-! ## 2.  `dyadicLimit X` is a modification: equal finite-dimensional distributions -/

/-- **Equal finite-dimensional distributions.**  The version and the process assign the same
probability to every vertex cylinder `{X_{i} = g i, i ∈ I}`: the `|I|` almost-sure identities
of `ae_dyadicLimit_eq_at` hold simultaneously off a single null set. -/
theorem measure_vertexCylinder_dyadicLimit (hi : AlmostEverywhereDefined P X) (I : Finset ℝ≥0)
    (g : ℝ≥0 → V) :
    P {ω | ∀ i ∈ I, dyadicLimit X i ω = some (g i)} =
      P {ω | ∀ i ∈ I, X i ω = some (g i)} := by
  have hae : ∀ᵐ ω ∂P, ∀ i ∈ (I : Set ℝ≥0), dyadicLimit X i ω = X i ω :=
    (ae_ball_iff I.countable_toSet).2 fun i _ => ae_dyadicLimit_eq_at hi i
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [hae] with ω hω
  constructor
  · intro h i hi'
    rw [← hω i hi']; exact h i hi'
  · intro h i hi'
    rw [hω i hi']; exact h i hi'

/-- **The version has the same law as the process on the cylinder σ-algebra.**  A modification
has the same finite-dimensional distributions, and the vertex cylinders are a generating
π-system (`StrongMarkov.generateFrom_vertexCylinders`).  Only property (i) is used. -/
theorem identDistrib_dyadicLimit_trajectory [Countable V] [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hi : AlmostEverywhereDefined P X) :
    IdentDistrib (fun ω => (fun s => dyadicLimit X s ω : Trajectory V))
      (fun ω => (fun s => X s ω : Trajectory V)) P P := by
  have hm1 : Measurable (fun ω => (fun s => dyadicLimit X s ω : Trajectory V)) :=
    measurable_pi_iff.2 fun s => measurable_dyadicLimit hX s
  have hm2 : Measurable (fun ω => (fun s => X s ω : Trajectory V)) := measurable_pi_iff.2 hX
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
  refine ext_of_generate_finite (vertexCylinders V) generateFrom_vertexCylinders
    isPiSystem_vertexCylinders ?_ ?_
  · rintro _ ⟨I, g, rfl⟩
    rw [Measure.map_apply hm1 (measurableSet_vertexCylinder I g),
      Measure.map_apply hm2 (measurableSet_vertexCylinder I g)]
    exact measure_vertexCylinder_dyadicLimit hi I g
  · rw [Measure.map_apply hm1 MeasurableSet.univ, Measure.map_apply hm2 MeasurableSet.univ]
    simp

/-- **The conclusion of Step 2 is modification-invariant.**  `ApproximatedAtFixedTimes` is a
fixed-time almost-sure statement, so it holds for `X` exactly when it holds for the version.

This is the half of the conjecture of §3 that *does* work, and isolating it pins the failure
down: transferring the conclusion back from `dyadicLimit X` to `X` costs nothing, so the whole
difficulty is getting the *hypothesis* `ShiftBound` for `dyadicLimit X` — see §3(a). -/
theorem approximatedAtFixedTimes_dyadicLimit_iff (hi : AlmostEverywhereDefined P X)
    {Xn : ℕ → ℝ≥0 → Ω → Option V} :
    ApproximatedAtFixedTimes P (dyadicLimit X) Xn ↔ ApproximatedAtFixedTimes P X Xn := by
  constructor
  · intro h t
    filter_upwards [h t, ae_dyadicLimit_eq_at hi t] with ω h1 h2
    exact h1.mono fun _ hn => hn.trans h2
  · intro h t
    filter_upwards [h t, ae_dyadicLimit_eq_at hi t] with ω h1 h2
    exact h1.mono fun _ hn => hn.trans h2.symm

/-! ## 2a.  Which properties the modification inherits -/

/-- **Property (i) transfers to the version**, with the same `ε`: on the interval given by (i)
at `t` the path of `X` is constant, hence so is the path of `dyadicLimit X`. -/
theorem almostEverywhereDefined_dyadicLimit (hi : AlmostEverywhereDefined P X) :
    AlmostEverywhereDefined P (dyadicLimit X) := by
  intro t
  filter_upwards [hi t] with ω hω
  obtain ⟨⟨x, hx⟩, ε, hε, hball⟩ := hω
  have ht : dyadicLimit X t ω = X t ω := dyadicLimit_eq_of_locallyConstant hε hball
  refine ⟨⟨x, by rw [ht]; exact hx⟩, ε, hε, fun s hs => ?_⟩
  have hst : dist s t < ε := Metric.mem_ball.1 hs
  have hs' : ∀ u ∈ Metric.ball s (ε - dist s t), X u ω = X s ω := by
    intro u hu
    have hus : dist u s < ε - dist s t := Metric.mem_ball.1 hu
    have h1 : dist u t < ε := lt_of_le_of_lt (dist_triangle u s t) (by linarith)
    rw [hball u (Metric.mem_ball.2 h1), hball s hs]
  rw [dyadicLimit_eq_of_locallyConstant (by linarith) hs', hball s hs, ht]

/-- **Property (v) transfers to the version**, using (ii) for the process: at a time `t ≥ T`
with `X_t = z`, property (ii) makes the path constant on `[t, t + ε)`, which contains a dyadic
ceiling point `q`; there the version equals the process, so `dyadicLimit X q ω = z` with
`q ≥ T`. -/
theorem recurrent_dyadicLimit {z : V} (hii : RightContinuous P X) (hv : Recurrent z P X) :
    Recurrent z P (dyadicLimit X) := by
  filter_upwards [hii, hv] with ω h2 h5
  intro T
  obtain ⟨t, hTt, hzt⟩ := h5 T
  obtain ⟨ε, hε, hIco⟩ := h2 t ⟨z, hzt⟩
  obtain ⟨k, hk⟩ := (eventually_dyadicCeil_mem_Ico t hε).exists
  set q := dyadicCeil k t with hqdef
  have hq1 : t ≤ q := hk.1
  have hq2 : q < t + ε := hk.2
  have hsum : q + (t + ε - q) = t + ε := add_tsub_cancel_of_le hq2.le
  have hconst : ∀ u ∈ Set.Ico q (q + (t + ε - q)), X u ω = X q ω := by
    intro u hu
    rw [hsum] at hu
    rw [hIco u ⟨le_trans hq1 hu.1, hu.2⟩, hIco q ⟨hq1, hq2⟩]
  refine ⟨q, le_trans hTt hq1, ?_⟩
  rw [dyadicLimit_eq_of_forall_Ico (tsub_pos_of_lt hq2) hconst, hIco q ⟨hq1, hq2⟩]
  exact hzt

/-! ## 3.  The clause Step 2 actually consumes

`PathAlmostEverywhereDefined` is the paper's "by Property (i), `X̃_s ∈ VG` for Lebesgue-a.e.
`s ≥ 0`", read pathwise — together with the measurability of the path that makes the reading
meaningful.  Everything `UniquenessLimit.lean` takes from `hii` and `hR` is this. -/

/-- **The pathwise form of "the process is at a vertex for Lebesgue-a.e. time".**  Almost
surely the path `s ↦ X_s ω` is Borel measurable and, for every horizon `t`, the set of times
in `[0,t]` at which the process is at `∞` is Lebesgue-null. -/
def PathAlmostEverywhereDefined (P : Measure Ω) (X : ℝ≥0 → Ω → Option V) : Prop :=
  ∀ᵐ ω ∂P, Measurable (fun s : ℝ≥0 => X s ω) ∧ ∀ t : ℝ≥0, sojournNone X t ω = 0

/-- Dominated convergence in (3.34) at a single outcome with a measurable path and null
`∞`-sojourn; no joint measurability is needed, only the measurability of this path.  (Obtained
from `UniquenessLimit.tendsto_sojourn_of_sojournNone_eq_zero` applied to the process frozen at
this outcome, which is trivially jointly measurable.) -/
theorem tendsto_sojourn_of_measurable_path [Countable V] {Gs : ℕ → Set V} (hGmono : Monotone Gs)
    (hcov : ∀ x, ∃ n, x ∈ Gs n) {ω : Ω} (hm : Measurable fun s : ℝ≥0 => X s ω) (t : ℝ≥0)
    (h0 : sojournNone X t ω = 0) :
    Tendsto (fun n => sojourn Gs X n t ω) atTop (𝓝 0) :=
  tendsto_sojourn_of_sojournNone_eq_zero (X := fun s (_ : Ω) => X s ω) hGmono hcov
    (hm.comp measurable_fst) t (ω := ω) h0

/-- **The right side of (3.34) goes to zero**, from the pathwise clause alone. -/
theorem ae_tendsto_sojourn_of_path [Countable V] {Gs : ℕ → Set V} (hGmono : Monotone Gs)
    (hcov : ∀ x, ∃ n, x ∈ Gs n) (hpath : PathAlmostEverywhereDefined P X) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sojourn Gs X n t ω) atTop (𝓝 0) := by
  filter_upwards [hpath] with ω hω
  exact tendsto_sojourn_of_measurable_path hGmono hcov hω.1 t (hω.2 t)

omit mΩ in
/-- `dist (t − r) t ≤ r` in `[0,∞)` (truncated subtraction).  A copy of the private
`UniquenessLimit.dist_tsub_le`. -/
private lemma dist_tsub_le' (t r : ℝ≥0) : dist (t - r) t ≤ (r : ℝ) := by
  rw [NNReal.dist_eq]
  rcases le_total r t with h | h
  · rw [NNReal.coe_sub h, sub_sub_cancel_left, abs_neg, abs_of_nonneg r.coe_nonneg]
  · rw [tsub_eq_zero_of_le h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]
    exact_mod_cast h

/-- **Step 2 without `RightContinuousAtInfty` and without (ii)** (Gwynne–Sung, p. 26).  For a
process satisfying property (i) and the pathwise clause `PathAlmostEverywhereDefined`, and
time changes `Xⁿ` satisfying (3.33)–(3.34): for each fixed `t`, almost surely `Xⁿ_t = X_t` for
all sufficiently large `n`.

The proof is `UniquenessLimit.approximatedAtFixedTimes_of_shiftBound`'s, with
`ae_tendsto_sojourn` (which needs (ii) and `hR`) replaced by `ae_tendsto_sojourn_of_path`.
Note that `[SFinite P]`, needed there for the Fubini exchange, has also disappeared. -/
theorem approximatedAtFixedTimes_of_shiftBound_of_path [Countable V] {Gs : ℕ → Set V}
    (hGmono : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n) (hi : AlmostEverywhereDefined P X)
    (hpath : PathAlmostEverywhereDefined P X) {Xn : ℕ → ℝ≥0 → Ω → Option V}
    (hshift : ∀ t, ShiftBound Gs P X Xn t) :
    ApproximatedAtFixedTimes P X Xn := by
  intro t
  filter_upwards [hi t, ae_tendsto_sojourn_of_path hGmono hcov hpath t, hshift t]
    with ω h1 h2 h3
  obtain ⟨⟨x, hx⟩, ε, hε, hball⟩ := h1
  obtain ⟨n₀, hn₀⟩ := hcov x
  have hεpos : (0 : ℝ≥0∞) < (ε.toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_pos]
    exact Real.toNNReal_pos.2 hε
  have hlt : ∀ᶠ n in atTop, sojourn Gs X n t ω < (ε.toNNReal : ℝ≥0∞) :=
    h2 (gt_mem_nhds hεpos)
  filter_upwards [hlt, eventually_ge_atTop n₀] with n hn hnn
  obtain ⟨r, hr1, hr2⟩ := h3 n ⟨x, hGmono hnn hn₀, hx⟩
  have hrε : (r : ℝ) < ε := by
    have h4 : (r : ℝ≥0∞) < (ε.toNNReal : ℝ≥0∞) := lt_of_le_of_lt hr1 hn
    rw [ENNReal.coe_lt_coe] at h4
    calc (r : ℝ) < (ε.toNNReal : ℝ) := by exact_mod_cast h4
      _ = ε := Real.coe_toNNReal ε hε.le
  rw [hr2]
  exact hball (t - r) (lt_of_le_of_lt (dist_tsub_le' t r) hrε)

/-! ## 4.  Two ways to get the clause -/

/-- **Joint measurability plus property (i) give the clause** (the Fubini of
`UniquenessLimit.ae_sojournNone_eq_zero`, at the integer horizons, extended to all horizons by
monotonicity).  No regularity whatsoever. -/
theorem pathAlmostEverywhereDefined_of_jointlyMeasurable [SFinite P]
    (hjm : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2) (hi : AlmostEverywhereDefined P X) :
    PathAlmostEverywhereDefined P X := by
  have hnone : ∀ s : ℝ≥0, P {ω | X s ω = none} = 0 := fun s => measure_none_eq_zero hi s
  have key : ∀ᵐ ω ∂P, ∀ n : ℕ, sojournNone X (n : ℝ≥0) ω = 0 :=
    ae_all_iff.2 fun n => ae_sojournNone_eq_zero hjm hnone (n : ℝ≥0)
  filter_upwards [key] with ω hω
  refine ⟨hjm.comp (measurable_id.prodMk measurable_const), fun t => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hcast : (t : ℝ) ≤ (((n : ℝ≥0) : ℝ)) := by exact_mod_cast hn
  refine measure_mono_null ?_ (hω n)
  exact fun s hs => ⟨⟨hs.1.1, le_trans hs.1.2 hcast⟩, hs.2⟩

/-- **Property (ii) together with `RightContinuousAtInfty` gives the clause**: the jointly
measurable version `dyadicLimit X` then agrees with `X` at every time, almost surely, so the
path of `X` is a.s. the path of the version. -/
theorem pathAlmostEverywhereDefined_of_rightContinuous [Countable V] [SFinite P]
    (hX : ∀ s, Measurable (X s)) (hi : AlmostEverywhereDefined P X)
    (hii : RightContinuous P X) (hR : RightContinuousAtInfty P X) :
    PathAlmostEverywhereDefined P X := by
  have h' : PathAlmostEverywhereDefined P (dyadicLimit X) :=
    pathAlmostEverywhereDefined_of_jointlyMeasurable (X := dyadicLimit X)
      (measurable_uncurry_dyadicLimit hX) (almostEverywhereDefined_dyadicLimit hi)
  filter_upwards [h', ae_dyadicLimit_eq hii hR] with ω hω hv
  have hpath : (fun s : ℝ≥0 => X s ω) = fun s : ℝ≥0 => dyadicLimit X s ω :=
    funext fun s => (hv s).symm
  refine ⟨by rw [hpath]; exact hω.1, fun t => ?_⟩
  have e : sojournNone X t ω = sojournNone (dyadicLimit X) t ω := by
    unfold sojournNone
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, hv]
  rw [e]
  exact hω.2 t

/-! ## 5.  The headline forms -/

/-- **Step 2 for a jointly measurable process needs only property (i)**: neither (ii) nor
`RightContinuousAtInfty` appears.  This is the `hR`-free variant of
`UniquenessLimit.approximatedAtFixedTimes_of_shiftBound`. -/
theorem approximatedAtFixedTimes_of_shiftBound_of_jointlyMeasurable [Countable V] [SFinite P]
    {Gs : ℕ → Set V} (hGmono : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n)
    (hjm : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2) (hi : AlmostEverywhereDefined P X)
    {Xn : ℕ → ℝ≥0 → Ω → Option V} (hshift : ∀ t, ShiftBound Gs P X Xn t) :
    ApproximatedAtFixedTimes P X Xn :=
  approximatedAtFixedTimes_of_shiftBound_of_path hGmono hcov hi
    (pathAlmostEverywhereDefined_of_jointlyMeasurable hjm hi) hshift

/-- **The new Step 2 subsumes the old one**: `UniquenessLimit`'s
`approximatedAtFixedTimes_of_shiftBound`, re-derived from
`approximatedAtFixedTimes_of_shiftBound_of_path`.  So replacing `hii`/`hR` by
`PathAlmostEverywhereDefined` is a strict weakening of the hypotheses, not a trade. -/
theorem approximatedAtFixedTimes_of_shiftBound_of_rightContinuous [Countable V] [SFinite P]
    {Gs : ℕ → Set V} (hGmono : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n)
    (hX : ∀ s, Measurable (X s)) (hi : AlmostEverywhereDefined P X)
    (hii : RightContinuous P X) (hR : RightContinuousAtInfty P X)
    {Xn : ℕ → ℝ≥0 → Ω → Option V} (hshift : ∀ t, ShiftBound Gs P X Xn t) :
    ApproximatedAtFixedTimes P X Xn :=
  approximatedAtFixedTimes_of_shiftBound_of_path hGmono hcov hi
    (pathAlmostEverywhereDefined_of_rightContinuous hX hi hii hR) hshift

/-! ## 6.  The drop-in replacement, and the exact change to `theorem16`'s hypothesis list

**Status after the repair of property (ii).**  `RightContinuousAtInfty` is now a conjunct of
`IsReflectedWalk` (`Theorem16Statement.lean`; it is not implied by the printed (i)–(vi), see
`Lemma311.not_hR`), so `theorem16` no longer carries `hR` at all and the substitution discussed
below is moot for the capstone's hypothesis list.  The analysis is kept because it is what it
was: a precise account of which consequence of (ii) + `RightContinuousAtInfty` Step 2 uses.
The text that follows describes the hypothesis list as it stood before the repair.

`Theorem16.approximatedBy_of_shiftBound` (`Theorem16.lean`) is the single place where the
capstone `theorem16` consumes its open hypothesis `hR`.  So the exact change is

    hR    : ∀ w 𝓨, IsReflectedWalk G w hmin 𝓨 → ∀ x, RightContinuousAtInfty (𝓨.P x) 𝓨.X
  ↦ hpath : ∀ w 𝓨, IsReflectedWalk G w hmin 𝓨 → ∀ x, PathAlmostEverywhereDefined (𝓨.P x) 𝓨.X

and nothing else moves: `approximatedBy_of_shiftBound_of_path` below has exactly the signature
of `approximatedBy_of_shiftBound` with `hR` replaced by `hpath`, so the substitution in
`theorem16` is a one-line edit.  `pathAlmostEverywhereDefined_of_isReflectedWalk` shows this is
a strict weakening — `hR` implies `hpath` for any family satisfying (i)–(vi), since (ii) is one
of those properties — and §3(c) shows the converse fails, so the new hypothesis is genuinely
easier to discharge than Lemma 3.11, Assertion 2.  What it is **not** is discharged: it is the
same open sojourn-accumulation question, named more accurately.

Two caveats, so that the accounting is honest.  First, the substitution removes `hR` from
`theorem16`'s *list*, not from the project: `hstep1` is Step 1, and Step 1 — Lemma 3.10, proved
in `StrongMarkov.lean` and applied in `UniquenessGeneralSide.lean` — needs the hitting times of
(3.31) to be stopping times and so carries `RightContinuousAtInfty` for the process it is
applied to (see those files' module docstrings).  Discharging `hstep1` therefore still needs
`hR`, and the gain here is confined to Step 2.  Second, `hpath` is not vacuous: by §3(c) it is
not a consequence of (i) and (ii), so it must still be proved from (i)–(vi). -/

variable {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}

/-- **Step 2 packaged as `ApproximatedBy`, without `RightContinuousAtInfty`.**  The `hR`-free
form of `Theorem16.approximatedBy_of_shiftBound`: for a process family satisfying (i)–(vi)
whose paths are almost surely measurable with Lebesgue-null `∞`-sojourn, the output
(3.33)–(3.34) of Step 1 already gives Step 2. -/
theorem approximatedBy_of_shiftBound_of_path [Countable V] {q : V → ℕ → ℝ≥0 → V → ℝ≥0∞}
    {𝓨 : ProcessFamily V} (h : IsReflectedWalk G w hmin 𝓨)
    (hpath : ∀ x : V, PathAlmostEverywhereDefined (𝓨.P x) 𝓨.X)
    (hstep : ∀ x : V, ∃ (Gs : ℕ → Set V) (Xn : ℕ → ℝ≥0 → 𝓨.Ω → Option V),
      Monotone Gs ∧ (∀ v : V, ∃ n, v ∈ Gs n) ∧ (∀ n s, Measurable (Xn n s)) ∧
        (∀ t, ShiftBound Gs (𝓨.P x) 𝓨.X Xn t) ∧
        ∀ n t y, 𝓨.P x {ω | Xn n t ω = some y} = q x n t y) :
    ApproximatedBy 𝓨 q := by
  intro x
  obtain ⟨Gs, Xn, hmono, hcov, hXn, hshift, hlaw⟩ := hstep x
  exact ⟨Xn, hXn, approximatedAtFixedTimes_of_shiftBound_of_path hmono hcov (h x).2.1
    (hpath x) hshift, hlaw⟩

/-- **`hpath` is implied by `hR`**, for any family satisfying (i)–(vi): property (ii) is part of
`IsReflectedWalk`, so `pathAlmostEverywhereDefined_of_rightContinuous` applies.  Hence
`approximatedBy_of_shiftBound_of_path` subsumes `Theorem16.approximatedBy_of_shiftBound`, and
substituting it into `theorem16` weakens that theorem's hypotheses. -/
theorem pathAlmostEverywhereDefined_of_isReflectedWalk [Countable V] {𝓨 : ProcessFamily V}
    (h : IsReflectedWalk G w hmin 𝓨) (hR : ∀ x : V, RightContinuousAtInfty (𝓨.P x) 𝓨.X)
    (x : V) : PathAlmostEverywhereDefined (𝓨.P x) 𝓨.X :=
  pathAlmostEverywhereDefined_of_rightContinuous 𝓨.measurable_X (h x).2.1 (h x).2.2.1 (hR x)

end Theorem16
end ReflectedWalk
