import PositiveQMetric.S18.T18TA2
import PositiveQMetric.S18.AssemblyAttachmentFalse

/-!
# D3b-Profiles: the §C probes on the label profiles (Proposition 13.19 per label, Lemma 13.28)

Target (finishing plan, D3b with D1 folded in): for the retyped record `S18PairPredecessorDataRPd`,
the label profiles — Lemma 13.28's finite profile family at the trial radius, in the paper's order
(`T18TA2Lemma1328At p D E c ARev pRev b₂ q₀ a b Ctr`, `S18/T18TA2.lean`), with Proposition 13.19's
contract `Ctr` giving, at every realization of the record's event and every label of the core,
`elig`, `hinsE` and the designated pair `heligD` of `S18SurvivorLabelCoreRWSPd`
(`S18/PathInsertCoresD.lean`).

The working event of a profile is T18-WL's `t18wlEvent D E r z θ` (`S18/T18WL.lean`): S17's local
working event for the recentred metrics, whose insertion clause is
`∀ PQ ∈ θ.El, weightedDistOn (D (h − h_r(z))) θ.w θ.Ui (PQ.1.1 0, PQ.2.1 1) < θ.a / 2`, with a
**field-independent** Borel set `θ.El` of arm-code pairs. The only way this clause reaches the
core's `hinsE` at the designated pair `(u, v)` of the common path (first entrance into the
collector ball, last visit) is `(u, v) = (PQ.1.1 0, PQ.2.1 1)` for some `PQ ∈ θ.El`
(`t18pdc3b_insertion_at_pair`). The designated contacts are random points of the collector
sphere, so `θ.El` must reach that sphere (`T18PDc3bElPairs`, hence `T18PDc3bElReach`).

**Probe "singular point" fires.** The insertion clause makes the working event demand, at every
first endpoint of `θ.El` — deterministic points, not points selected by a path — finite distance
to another point (`t18pdc3b_event_finiteDist`, `t18pdc3b_event_nonsingular`; for `D h` itself
almost surely, `t18pdc3b_nonsingular_ae`). With the contract the El route needs, a singular point
anywhere on the collector sphere kills the working event (`t18pdc3b_not_event_of_singular`), the
level is not good once that happens with probability `> q₀` at one site
(`t18pdc3b_not_goodLevel`), and Lemma 13.28 at the trial radius is then false for that contract
(`t18pdc3b_lemma1328At_false`): FALSE-IN-SETTING under the sphere form
`T18PDc3bSphereSingular` of `T18PDcSingularDense`. The paper's eligible set is metric-dependent
(Definition 13.20's incoming-arm codes, (13.17) uses `D[K]`; Lemma 13.23 covers "every contact of
every arm in K"; text 3480: "This applies only to actual path contacts, not to all points on the
boundary"), which T18-WL's field-independent `El` cannot express (class M).

**Not refuted: the port form.** If the eligible endpoints are deterministic menu ports (a countable
set), the event's demand is at deterministic points, which are almost surely nonsingular
(`t18pdc3b_ports_nonsingular_ae`); the insertion at actual contacts then needs the access from the
actual contacts to the ports, which the event does not contain (QAUDIT-9's D3b caveat).
`t18pdc3b_weightedDistOn_le_of_ports` is the deterministic bridge (access + port insertion +
access ⇒ insertion) for that route.

**Degenerate instance.** `θ.a ≤ 0` forces `θ.El = ∅` on the event
(`t18pdc3b_El_empty_of_a_nonpos`), and with `θ.El = ∅` the insertion clause is void
(`t18pdc3b_insertionClause_of_El_empty`); so a contract must ask `0 < θ.a` and `θ.El ≠ ∅`
(T18-TA2's degenerate datum `t18ta2TrivData` has both degenerate).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## Generic facts -/

/-- A weighted internal distance from a point at infinite distance is infinite, once the weight is
bounded below by a positive constant on the region. -/
theorem t18pdc3b_weightedDistOn_eq_top {α : Type*} (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    {c : ℝ} (hc : 0 < c) (hw : ∀ u ∈ U, c ≤ w u) {x y : α} (hxy : D (x, y) = ⊤) :
    D.weightedDistOn w U (x, y) = ⊤ := by
  unfold ExtMetric.weightedDistOn
  refine top_le_iff.1 (le_weylDistOn fun P _ h0 h1 hS => ?_)
  have hinf : ENNReal.ofReal c ≤ infAlong (w ∘ D.val) P 0 1 := by
    refine le_iInf₂ fun s hs => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨u, hu, hPu⟩ := hS hs
    simp only [Function.comp]
    rw [← hPu]
    exact hw u hu
  have hlen : ⊤ ≤ curveLength P 0 1 := by
    have h := edist_le_curveLength P (zero_le_one : (0 : ℝ) ≤ 1)
    rw [h0, h1, ExtMetric.edist_pt, hxy] at h
    exact h
  have hsingle := le_partitionSup_single
    (g := fun u v => infAlong (w ∘ D.val) P u v * curveLength P u v) (zero_le_one : (0 : ℝ) ≤ 1)
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal c * ⊤ := (ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne').symm
    _ ≤ infAlong (w ∘ D.val) P 0 1 * curveLength P 0 1 := mul_le_mul' hinf hlen
    _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P 0 1 := hsingle

/-- A positive continuous weight is bounded below by a positive constant on a compact set. -/
theorem t18pdc3b_weight_lb {d : ℕ} (w : PositiveWeight (Space d)) {K : Set (Space d)}
    (hK : IsCompact K) : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, c ≤ w.toContinuousMap u := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨1, one_pos, by simp [hK0]⟩
  · obtain ⟨x, -, hmin⟩ := hK.exists_isMinOn hKne w.toContinuousMap.continuous.continuousOn
    exact ⟨w.toContinuousMap x, w.pos x, fun u hu => hmin hu⟩

/-- Nonsingularity for a positive multiple of a metric gives nonsingularity for the metric. -/
theorem t18pdc3b_nonsingular_of_scale {α : Type*} (D : ExtMetric α) {c : ℝ} (hc : 0 < c) {x : α}
    (h : (D.scale c hc).Nonsingular x) : D.Nonsingular x := by
  obtain ⟨y, hyx, hfin⟩ := h
  refine ⟨y, hyx, ?_⟩
  unfold ExtMetric.FiniteDist at hfin ⊢
  by_contra hD
  have htop : D (x, y) = ⊤ := top_le_iff.1 (not_lt.1 hD)
  have h2 : (D.scale c hc) (x, y) = ⊤ := by
    show ENNReal.ofReal c * D (x, y) = ⊤
    rw [htop]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'
  rw [h2] at hfin
  exact lt_irrefl _ hfin

/-! ## The working event's insertion clause at the endpoints of `θ.El` -/

/-- **The insertion clause of T18-WL's working event**, at one eligible arm-code pair: the
recentred weighted internal cost in `θ.Ui` between the two contacts is `< θ.a/2`. -/
theorem t18pdc3b_event_insertion {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) {h : Distribution p.d} (hh : h ∈ t18wlEvent D E r z θ)
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)} (hPQ : PQ ∈ θ.El) :
    (D (t18wlRec r z h)).toExtMetric.weightedDistOn (⇑θ.w.toContinuousMap) θ.Ui
      (PQ.1.1 0, PQ.2.1 1) < ENNReal.ofReal (θ.a / 2) :=
  hh.2.2 PQ hPQ

/-- **The only route from the working event to an insertion bound at a given pair `(u, v)`**: the
pair must be the endpoint pair of some eligible arm-code pair of `θ.El` (`θ.El` does not depend on
the field). -/
theorem t18pdc3b_insertion_at_pair {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) {h : Distribution p.d} (hh : h ∈ t18wlEvent D E r z θ) {u v : Space p.d}
    (huv : ∃ PQ ∈ θ.El, PQ.1.1 0 = u ∧ PQ.2.1 1 = v) :
    (D (t18wlRec r z h)).toExtMetric.weightedDistOn (⇑θ.w.toContinuousMap) θ.Ui (u, v) <
      ENNReal.ofReal (θ.a / 2) := by
  obtain ⟨PQ, hPQ, rfl, rfl⟩ := huv
  exact t18pdc3b_event_insertion D E r z θ hh hPQ

/-- **Probe "singular point", step 1: the working event forces finite distance at the endpoints of
`θ.El`** (deterministic points), for the recentred metric. -/
theorem t18pdc3b_event_finiteDist {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) (hθ : θ.Admissible) {h : Distribution p.d}
    (hh : h ∈ t18wlEvent D E r z θ)
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)} (hPQ : PQ ∈ θ.El) :
    (D (t18wlRec r z h)).toExtMetric (PQ.1.1 0, PQ.2.1 1) < ⊤ := by
  obtain ⟨c, hc, hcK⟩ := t18pdc3b_weight_lb θ.w hθ.hcpt
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  have htop := t18pdc3b_weightedDistOn_eq_top (D (t18wlRec r z h)).toExtMetric
    (⇑θ.w.toContinuousMap) θ.Ui hc (fun u hu => hcK u (subset_closure (Or.inr hu))) hne
  have hlt := t18pdc3b_event_insertion D E r z θ hh hPQ
  rw [htop] at hlt
  exact not_top_lt hlt

/-- **Probe "singular point", step 2: the working event forces every first endpoint of `θ.El`
(with a distinct second endpoint) to be a nonsingular point of the recentred metric.** -/
theorem t18pdc3b_event_nonsingular {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) (hθ : θ.Admissible) {h : Distribution p.d}
    (hh : h ∈ t18wlEvent D E r z θ)
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)} (hPQ : PQ ∈ θ.El)
    (hne : PQ.1.1 0 ≠ PQ.2.1 1) :
    (D (t18wlRec r z h)).toExtMetric.Nonsingular (PQ.1.1 0) :=
  ⟨PQ.2.1 1, hne.symm, t18pdc3b_event_finiteDist D E r z θ hθ hh hPQ⟩

/-- **The same for the field's own metric, almost surely** (the recentred metric is a positive
multiple of `D h`, `t18wl_rec_eq_scale_ae`). -/
theorem t18pdc3b_nonsingular_ae (p : Parameters) (D E : Rule p) (hD : PreStrong p D) :
    ∀ᵐ h ∂i11Law p, ∀ (r : ℝ) (z : Space p.d) (θ : T18WLData p.d), θ.Admissible →
      h ∈ t18wlEvent D E r z θ → ∀ PQ ∈ θ.El, PQ.1.1 0 ≠ PQ.2.1 1 →
        (i11Metric D h).Nonsingular (PQ.1.1 0) := by
  filter_upwards [t18wl_rec_eq_scale_ae p D hD] with h hsc r z θ hθ hh PQ hPQ hne
  have h1 := t18pdc3b_event_nonsingular D E r z θ hθ hh hPQ hne
  rw [hsc r z] at h1
  exact t18pdc3b_nonsingular_of_scale _ _ h1

/-! ## The contract the El route needs, and the conditional refutation -/

/-- **The El route's contract at the collector sphere** `{ρ(· − z) = ρ}`: every pair of distinct
sphere points is the endpoint pair of an eligible arm-code pair. This is what feeding `hinsE` at
the designated pair of every realization through `t18pdc3b_insertion_at_pair` asks, when the
designated contacts can be any two points of the sphere. -/
def T18PDc3bElPairs {d : ℕ} (θ : T18WLData d) (z : Space d) (ρ : ℝ) : Prop :=
  ∀ u v : Space d, cubicalRadius (u - z) = ρ → cubicalRadius (v - z) = ρ → u ≠ v →
    ∃ PQ ∈ θ.El, PQ.1.1 0 = u ∧ PQ.2.1 1 = v

/-- **Reach form**: every point of the sphere is a first endpoint of an eligible pair with a
distinct second endpoint. -/
def T18PDc3bElReach {d : ℕ} (θ : T18WLData d) (z : Space d) (ρ : ℝ) : Prop :=
  ∀ u : Space d, cubicalRadius (u - z) = ρ → ∃ PQ ∈ θ.El, PQ.1.1 0 = u ∧ PQ.2.1 1 ≠ u

/-- The pair form gives the reach form (the antipode `2z − u` is a second sphere point). -/
theorem t18pdc3b_elReach_of_elPairs {d : ℕ} {θ : T18WLData d} {z : Space d} {ρ : ℝ} (hρ : 0 < ρ)
    (h : T18PDc3bElPairs θ z ρ) : T18PDc3bElReach θ z ρ := by
  intro u hu
  have hv : cubicalRadius ((z - (u - z)) - z) = ρ := by
    have : (z - (u - z)) - z = -(u - z) := by abel
    rw [this, ← hu]
    simp only [cubicalRadius, PiLp.neg_apply]
    exact norm_neg (fun i : Fin d => (u - z) i)
  have hne : u ≠ z - (u - z) := by
    intro he
    have h0 : u - z = 0 := by
      have : (2 : ℝ) • (u - z) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [he]
        abel
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [h0] at hu
    have hz : cubicalRadius (0 : Space d) = 0 := by
      simp only [cubicalRadius, PiLp.zero_apply]
      exact norm_zero
    linarith
  obtain ⟨PQ, hPQ, h0, h1⟩ := h u _ hu hv hne
  exact ⟨PQ, hPQ, h0, h1 ▸ hne.symm⟩

/-- **Probe "singular point", step 3: with the El route's contract, a singular point of the
recentred metric anywhere on the collector sphere kills the working event.** -/
theorem t18pdc3b_not_event_of_singular {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) (hθ : θ.Admissible) {ρ : ℝ} (hreach : T18PDc3bElReach θ z ρ)
    {h : Distribution p.d} {u : Space p.d} (hu : cubicalRadius (u - z) = ρ)
    (hsing : ¬ (D (t18wlRec r z h)).toExtMetric.Nonsingular u) : h ∉ t18wlEvent D E r z θ := by
  intro hh
  obtain ⟨PQ, hPQ, h0, h1⟩ := hreach u hu
  have hne : PQ.1.1 0 ≠ PQ.2.1 1 := by rw [h0]; exact fun he => h1 he.symm
  have hns := t18pdc3b_event_nonsingular D E r z θ hθ hh hPQ hne
  rw [h0] at hns
  exact hsing hns

/-- **Singular points on a collector sphere, with probability `> q₀`** (the sphere form of
`T18PDcSingularDense`; for `Q² < 2(d − 1)` the singular set, of dimension `d − Q²/2`, meets every
fixed sphere piece): at the level `J` some site `z` has a singular point of `D_h` on its collector
sphere `{ρ(· − z) = ρ J}` with probability `> q₀`. -/
def T18PDc3bSphereSingular (p : Parameters) (D : Rule p) (q₀ : ℝ) (ρ : ℤ → ℝ) (J : ℤ) : Prop :=
  ∃ z : Space p.d, ENNReal.ofReal q₀ <
    i11Law p {h | ∃ u, cubicalRadius (u - z) = ρ J ∧ ¬ (i11Metric D h).Nonsingular u}

/-- **Probe "singular point", step 4: the level is not good** for a family whose members all have
the El route's contract at the level's sphere, once the sphere carries a singular point with
probability `> q₀` at one site. -/
theorem t18pdc3b_not_goodLevel (p : Parameters) (D E : Rule p) (hD : PreStrong p D) {ι : Type*}
    (Θ : Space p.d → ℤ → ι → T18WLData p.d) (q₀ : ℝ) (ρ : ℤ → ℝ) (J : ℤ)
    (hreach : ∀ z k, (Θ z J k).Admissible ∧ T18PDc3bElReach (Θ z J k) z (ρ J))
    (hsing : T18PDc3bSphereSingular p D q₀ ρ J) :
    J ∉ t18pdbGoodLevels p q₀ (t18wlWork p D E Θ) := by
  intro hJ
  obtain ⟨z, hz⟩ := hsing
  have hsub : {h : Distribution p.d | ∃ u, cubicalRadius (u - z) = ρ J ∧
      ¬ (i11Metric D h).Nonsingular u} ≤ᵐ[i11Law p]
      {h : Distribution p.d | ¬ t18wlWork p D E Θ h z J} := by
    filter_upwards [t18wl_rec_eq_scale_ae p D hD] with h hsc
    rintro ⟨u, hu, hns⟩ ⟨k, hk⟩
    refine t18pdc3b_not_event_of_singular D E _ z (Θ z J k) (hreach z k).1 (hreach z k).2 hu ?_ hk
    rw [hsc]
    exact fun hn => hns (t18pdc3b_nonsingular_of_scale _ _ hn)
  exact lt_irrefl _ (lt_of_lt_of_le hz ((measure_mono_ae hsub).trans (hJ z)))

/-- **The conditional refutation (FALSE-IN-SETTING): Lemma 13.28 at the trial radius, with a
contract that makes the working event's insertion reach the collector sphere, is false** once
some cap level exists and singular points sit on collector spheres with probability `> q₀`. -/
theorem t18pdc3b_lemma1328At_false (p : Parameters) (D E : Rule p) (hD : PreStrong p D)
    (c : ℝ → ℝ) (ARev pRev b₂ q₀ a b : ℝ) (Ctr : T18WLData p.d → Space p.d → ℤ → Prop)
    (ρ : ℤ → ℝ) (hCtr : ∀ θ z j, θ.Fits a b z j → Ctr θ z j → T18PDc3bElReach θ z (ρ j))
    (hcap : (t18pdaCapLevels p D E c ARev pRev b₂).Nonempty)
    (hsing : ∀ J, T18PDc3bSphereSingular p D q₀ ρ J) :
    ¬ T18TA2Lemma1328At p D E c ARev pRev b₂ q₀ a b Ctr := by
  rintro ⟨σ₀, hσ₀⟩
  obtain ⟨N, Θ, hΘ, hgood⟩ := hσ₀ σ₀ le_rfl
  obtain ⟨j, hj⟩ := hcap
  exact t18pdc3b_not_goodLevel p D E hD Θ q₀ ρ (j + σ₀)
    (fun z k => ⟨(hΘ z _ k).1.1, hCtr _ _ _ (hΘ z _ k).1 (hΘ z _ k).2⟩) (hsing _) (hgood j hj)

/-- The pair form of the contract (the one `hinsE` at every designated pair asks) is covered:
it gives the reach form at positive radius. -/
theorem t18pdc3b_lemma1328At_false_pairs (p : Parameters) (D E : Rule p) (hD : PreStrong p D)
    (c : ℝ → ℝ) (ARev pRev b₂ q₀ a b : ℝ) (Ctr : T18WLData p.d → Space p.d → ℤ → Prop)
    (ρ : ℤ → ℝ) (hρ : ∀ j, 0 < ρ j)
    (hCtr : ∀ θ z j, θ.Fits a b z j → Ctr θ z j → T18PDc3bElPairs θ z (ρ j))
    (hcap : (t18pdaCapLevels p D E c ARev pRev b₂).Nonempty)
    (hsing : ∀ J, T18PDc3bSphereSingular p D q₀ ρ J) :
    ¬ T18TA2Lemma1328At p D E c ARev pRev b₂ q₀ a b Ctr :=
  t18pdc3b_lemma1328At_false p D E hD c ARev pRev b₂ q₀ a b Ctr ρ
    (fun θ z j hf hc => t18pdc3b_elReach_of_elPairs (hρ j) (hCtr θ z j hf hc)) hcap hsing

/-! ## Degenerate instances -/

/-- **Degenerate insertion charge**: with `θ.a ≤ 0` the working event forces `θ.El = ∅`. -/
theorem t18pdc3b_El_empty_of_a_nonpos {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) (ha : θ.a ≤ 0) {h : Distribution p.d} (hh : h ∈ t18wlEvent D E r z θ) :
    θ.El = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun PQ hPQ => ?_
  have hlt := t18pdc3b_event_insertion D E r z θ hh hPQ
  rw [ENNReal.ofReal_of_nonpos (by linarith)] at hlt
  exact not_lt_zero hlt

/-- **Empty eligible set**: the insertion clause is void (it says nothing at any contact). -/
theorem t18pdc3b_insertionClause_of_El_empty {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) (hEl : θ.El = ∅) (h : Distribution p.d) :
    ∀ PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d),
      (h, PQ) ∈ (Prod.snd ⁻¹' θ.El : Set (Distribution p.d × _)) →
      (h, PQ) ∈ S17.localInsertionObligation (fun g => D (t18wlRec r z g)) (⇑θ.w.toContinuousMap)
        θ.Ui θ.a := by
  intro PQ hPQ
  have : PQ ∈ θ.El := hPQ
  rw [hEl] at this
  exact absurd this (Set.notMem_empty _)

/-! ## The port form is not refuted by this probe -/

/-- **Deterministic ports are almost surely nonsingular**: if the eligible endpoints lie in a
countable deterministic set (a rational port menu), the working event's demand is met almost surely
at all of them at once (point finiteness, `s18_nonsingular_ae`). -/
theorem t18pdc3b_ports_nonsingular_ae (p : Parameters) (hfin : I10DeterministicPointFinitenessInput p)
    {D : Rule p} (hD : Canonical p D) {F : Set (Space p.d)} (hF : F.Countable) :
    ∀ᵐ h ∂i11Law p, ∀ x ∈ F, (i11Metric D h).Nonsingular x :=
  (ae_ball_iff hF).2 fun x _ => s18_nonsingular_ae p hfin hD x

/-- **The port route's deterministic bridge**: access from `u` to the port `p'`, port-to-port
insertion and access from the port `q'` to `v`, all in the region `S`, bound the insertion at
`(u, v)`. -/
theorem t18pdc3b_weightedDistOn_le_of_ports {α : Type*} (D : ExtMetric α) (w : α → ℝ) (S : Set α)
    {u v p' q' : α} {A₁ A₂ A₃ : ℝ≥0∞}
    (hup : D.weightedDistOn w S (u, p') ≤ A₁) (hpq : D.weightedDistOn w S (p', q') ≤ A₂)
    (hqv : D.weightedDistOn w S (q', v) ≤ A₃) :
    D.weightedDistOn w S (u, v) ≤ A₁ + A₂ + A₃ := by
  unfold ExtMetric.weightedDistOn at *
  calc weylDistOn (w ∘ D.val) (D.pt '' S) (D.pt u) (D.pt v)
      ≤ weylDistOn (w ∘ D.val) (D.pt '' S) (D.pt u) (D.pt q') +
          weylDistOn (w ∘ D.val) (D.pt '' S) (D.pt q') (D.pt v) := weylDistOn_triangle _ _ _
    _ ≤ (weylDistOn (w ∘ D.val) (D.pt '' S) (D.pt u) (D.pt p') +
          weylDistOn (w ∘ D.val) (D.pt '' S) (D.pt p') (D.pt q')) +
          weylDistOn (w ∘ D.val) (D.pt '' S) (D.pt q') (D.pt v) := by
        gcongr
        exact weylDistOn_triangle _ _ _
    _ ≤ A₁ + A₂ + A₃ := by gcongr

end PositiveQMetric

#print axioms PositiveQMetric.t18pdc3b_weightedDistOn_eq_top
#print axioms PositiveQMetric.t18pdc3b_weight_lb
#print axioms PositiveQMetric.t18pdc3b_nonsingular_of_scale
#print axioms PositiveQMetric.t18pdc3b_event_insertion
#print axioms PositiveQMetric.t18pdc3b_insertion_at_pair
#print axioms PositiveQMetric.t18pdc3b_event_finiteDist
#print axioms PositiveQMetric.t18pdc3b_event_nonsingular
#print axioms PositiveQMetric.t18pdc3b_nonsingular_ae
#print axioms PositiveQMetric.t18pdc3b_elReach_of_elPairs
#print axioms PositiveQMetric.t18pdc3b_not_event_of_singular
#print axioms PositiveQMetric.t18pdc3b_not_goodLevel
#print axioms PositiveQMetric.t18pdc3b_lemma1328At_false
#print axioms PositiveQMetric.t18pdc3b_lemma1328At_false_pairs
#print axioms PositiveQMetric.t18pdc3b_El_empty_of_a_nonpos
#print axioms PositiveQMetric.t18pdc3b_insertionClause_of_El_empty
#print axioms PositiveQMetric.t18pdc3b_ports_nonsingular_ae
#print axioms PositiveQMetric.t18pdc3b_weightedDistOn_le_of_ports
