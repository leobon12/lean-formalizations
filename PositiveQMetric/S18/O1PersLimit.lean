import PositiveQMetric.S18.O1PersRoute
import PositiveQMetric.S15.ArmPassage
import PositiveQMetric.S18.O1FrameWit
import PositiveQMetric.S18.T18PDc3bR4
import PositiveQMetric.S18.T18D1R4Restore

/-!
# O1-Pers, part 0: the limit facts (QAUDIT-9 §N, N4.5)

For a convergent configuration sequence `y k → yinf` (`O1CfgConv`: epigraph convergence of `A` and `B`, convergence
at rational pairs, every bit eventually equal), and for N4.4's coupling `(X k, Y)`:

**(a) Density of the retained success bits in the limit.**
* `o1pers_bits_closed_limit` — for every CLOSED set `S` of bit sequences (product topology; in particular every set
  determined by finitely many bits, and every countable intersection of such sets, e.g. the annular density events at
  all scales of a window), `P(binf ∉ S) ≤ η` as soon as `P(b k ∉ S) ≤ η` for every `k` and the bits converge a.s.
  Only continuity from below is used; nothing is assumed measurable.
* `o1pers_cfg_bits_limit` — the same for configurations (`O1CfgConv` a.s.), and `o1pers_cfg_bits_limit_law` with
  the approximants' laws transported to the field law (`P.map (X k) = μ`).
* `o1pers_finDet_isClosed` — a set determined by finitely many bits is closed (clopen).
* `o1pers_allArm_limit` — a retained success passes to the limit metric (`S15.allArm_passage_of_continuous`) at a
  relaxed annulus (smaller hole, larger outer region and buffer): the limit does NOT get the approximants' annulus
  itself.

**(b) Closedness of the marks.** The closed form is Lemma 13.30's witness (13.22) with endpoints in a FINITE rational
menu (`O1Wit`, `S18/O1FrameWit.lean`): `o1pers_wit_closed` — if infinitely many `y k` carry a menu witness at
`(a, L)`, the limit carries one at `(a', L')` for every `a' < a`, `L' > L` (Mreg compact). Its two ingredients:
* `o1pers_ratPair_ge_of_frequently` — lower bounds at rational pairs pass (rational-pair convergence);
* `o1pers_internal_le_of_frequently` — upper bounds on internal distances in a compact set pass (contrapositive of
  `S17.eventually_compactLower`).
Lower bounds on INTERNAL distances, and comparisons `c · B_int ≤ A_int` at arbitrary points, do not pass by these
tools (they go the other way: Lemma 13.22); see the report (§3) for why the capped-witness event is not closed.
* `o1pers_openInf_ge_of_frequently` — Lemma 13.30's exit tests: a lower bound for `B(q, ·)` on an open set `U` passes
  to the limit, using the limit's rational density (4115–4117: "intrinsic rational density inside the open targets
  passes their infima").

**(c) Closedness of eligibility.** `o1pers_armSpeed_closed` — the speed bound of an arm code for the arm metric
`A[K]` passes to the limit when `K` is compact (finite speed forces the code into `K`, `o1pers_weyl_mem`);
`o1pers_eligible_closed` — R4-a's unit eligibility at a fixed pair passes from infinitely many `y k` to `yinf`.
Compactness of `K` is needed (it is not a field of `T18PDc3bArmData`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-! ## (a) Density of the retained bits -/

/-- A set of bit sequences determined by finitely many bits. -/
def O1PersFinDet (S : Set (ℕ → Bool)) : Prop :=
  ∃ I : Finset ℕ, ∀ β β' : ℕ → Bool, (∀ i ∈ I, β i = β' i) → (β ∈ S ↔ β' ∈ S)

/-- Coordinatewise eventual equality is convergence in the product of discrete spaces. -/
theorem o1pers_bits_tendsto {b : ℕ → ℕ → Bool} {binf : ℕ → Bool} (h : ∀ i, ∀ᶠ k in atTop, b k i = binf i) :
    Tendsto b atTop (𝓝 binf) := by
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_const_nhds.congr' (EventuallyEq.symm (h i))

/-- A set determined by finitely many bits is closed. -/
theorem o1pers_finDet_isClosed {S : Set (ℕ → Bool)} (hS : O1PersFinDet S) : IsClosed S := by
  obtain ⟨I, hI⟩ := hS
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro β hβ
  have hnhds : {β' : ℕ → Bool | ∀ i ∈ I, β' i = β i} ∈ 𝓝 β := by
    have : ∀ i ∈ I, {β' : ℕ → Bool | β' i = β i} ∈ 𝓝 β := fun i _ =>
      (continuous_apply i).continuousAt.preimage_mem_nhds (isOpen_discrete {β i} |>.mem_nhds rfl)
    simpa only [Set.ofPred_forall] using (Filter.biInter_finset_mem I).mpr this
  filter_upwards [hnhds] with β' hβ'
  exact fun h => hβ ((hI β' β hβ').mp h)

/-- **N4.5(a), generic form** (the closed-set half of the portmanteau theorem, for almost-sure convergence, with no
measurability): if the bits converge almost surely and every approximant fails a closed bit-event with probability
`≤ η`, so does the limit. -/
theorem o1pers_bits_closed_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {S : Set (ℕ → Bool)}
    (hS : IsClosed S) (b : ℕ → Ω → ℕ → Bool) (binf : Ω → ℕ → Bool)
    (hconv : ∀ᵐ ω ∂P, ∀ i, ∀ᶠ k in atTop, b k ω i = binf ω i) {η : ℝ≥0∞}
    (hk : ∀ k, P {ω | b k ω ∉ S} ≤ η) : P {ω | binf ω ∉ S} ≤ η := by
  set B : ℕ → Set Ω := fun m => {ω | ∀ k, m ≤ k → b k ω ∉ S} with hBdef
  have hmono : Monotone B := fun m m' hmm' ω hω k hk => hω k (hmm'.trans hk)
  have hsub : {ω | binf ω ∉ S} ≤ᵐ[P] (⋃ m, B m : Set Ω) := by
    filter_upwards [hconv] with ω hω hω'
    have ht := o1pers_bits_tendsto hω
    have hev : ∀ᶠ k in atTop, b k ω ∈ Sᶜ := ht.eventually (hS.isOpen_compl.mem_nhds hω')
    obtain ⟨m, hm⟩ := eventually_atTop.mp hev
    exact mem_iUnion.mpr ⟨m, fun k hk => hm k hk⟩
  calc P {ω | binf ω ∉ S} ≤ P (⋃ m, B m) := measure_mono_ae hsub
    _ = ⨆ m, P (B m) := hmono.measure_iUnion
    _ ≤ η := iSup_le fun m =>
        (measure_mono fun ω (hω : ω ∈ B m) => (hω : ∀ k, m ≤ k → b k ω ∉ S) m le_rfl).trans (hk m)

/-- **N4.5(a) for configurations**: along an almost surely convergent configuration sequence (`O1CfgConv`), a closed
bit-event failing with probability `≤ η` for every approximant fails with probability `≤ η` in the limit. -/
theorem o1pers_cfg_bits_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Yk : ℕ → Ω → O1Cfg d)
    (Y : Ω → O1Cfg d) (hconv : ∀ᵐ ω ∂P, O1CfgConv (fun k => Yk k ω) (Y ω)) {S : Set (ℕ → Bool)}
    (hS : IsClosed S) {η : ℝ≥0∞} (hk : ∀ k, P {ω | (Yk k ω).bit ∉ S} ≤ η) :
    P {ω | (Y ω).bit ∉ S} ≤ η :=
  o1pers_bits_closed_limit P hS (fun k ω => (Yk k ω).bit) (fun ω => (Y ω).bit)
    (hconv.mono fun _ hω => hω.2.2.2.2) hk

/-- **N4.5(a) with the approximants' laws** (the form produced by N4.4, `o1lim_coupling_of`): `X k` has law `μ`, the
`k`-th configuration is `cfg k (X k)`, and the bit-event of `cfg k` fails with `μ`-probability `≤ η`. -/
theorem o1pers_cfg_bits_limit_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {F : Type*}
    [MeasurableSpace F] (μ : Measure F) (X : ℕ → Ω → F) (hX : ∀ k, AEMeasurable (X k) P)
    (hlaw : ∀ k, P.map (X k) = μ) (cfg : ℕ → F → O1Cfg d) (Y : Ω → O1Cfg d)
    (hconv : ∀ᵐ ω ∂P, O1CfgConv (fun k => cfg k (X k ω)) (Y ω)) {S : Set (ℕ → Bool)} (hS : IsClosed S)
    (hmeas : ∀ k, NullMeasurableSet {h | (cfg k h).bit ∉ S} μ) {η : ℝ≥0∞}
    (hk : ∀ k, μ {h | (cfg k h).bit ∉ S} ≤ η) : P {ω | (Y ω).bit ∉ S} ≤ η := by
  refine o1pers_cfg_bits_limit P (fun k ω => cfg k (X k ω)) Y hconv hS fun k => ?_
  have h := Measure.map_apply₀ (hX k) ((hlaw k).symm ▸ hmeas k)
  rw [hlaw k] at h
  calc P {ω | (cfg k (X k ω)).bit ∉ S} = P (X k ⁻¹' {h | (cfg k h).bit ∉ S}) := rfl
    _ = μ {h | (cfg k h).bit ∉ S} := h.symm
    _ ≤ η := hk k

/-- **A retained success passes to the limit at a relaxed annulus** (Lemma 13.22(3) with SV-15.8's passage,
`S15.allArm_passage_of_continuous`): if the bit `i` is `true` in the limit and the bit's meaning for each
configuration is the all-arm success at the annulus `(hole', outer', buffer')`, the limit has the all-arm success at
every annulus `(hole, outer, buffer)` with an `a₀`-margin. -/
theorem o1pers_allArm_limit {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (hLen : ∀ k, (y k).B.toExtMetric.IsLength)
    (hballs : ∀ k (x : Space d), Bornology.IsBounded {z : Space d | (y k).B (z, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {z : Space d | yinf.B (z, x) ≤ 1})
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ)
    {hole outer buffer hole' outer' buffer' Kb : Set (Space d)} {C : ℝ} (i : ℕ)
    (hsem : ∀ k, (y k).bit i = true → S15.AllArmAnnulus (y k).B.toExtMetric hole' outer' buffer' univ C)
    (hbit : yinf.bit i = true)
    (hholeOuter : hole ⊆ outer) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hholeBuf : ∀ y ∈ hole, ∀ z, dist z y < a₀ → z ∈ hole')
    (houterBuf : ∀ y, y ∉ outer → ∀ z, dist z y < a₀ → z ∉ outer')
    (hKb : IsCompact Kb) (hbufK : buffer' ⊆ Kb) (hbufcl : closure buffer' ⊆ buffer) :
    S15.AllArmAnnulus yinf.B.toExtMetric hole outer buffer univ C := by
  have hval : Continuous yinf.B.toExtMetric.val := yinf.B.continuous_val_of_bounded_balls hbounded
  have hvaln : ∀ k, Continuous (y k).B.toExtMetric.val := fun k =>
    (y k).B.continuous_val_of_bounded_balls (hballs k)
  have hquant := o1pers_quantInput hconv.2.1 hconv.2.2.2.1 hLen hballs hbounded hdens
  have hsucc : ∀ᶠ k in atTop, S15.AllArmAnnulus (y k).B.toExtMetric hole' outer' buffer' univ C :=
    (hconv.2.2.2.2 i).mono fun k hk => hsem k (hk.trans hbit)
  exact S15.allArm_passage_of_continuous (fun k => (y k).B.toExtMetric) yinf.B hval hvaln hquant
    (o1pers_epiInput hconv.2.1) hholeOuter ha₀ hholeBuf houterBuf hKb hbufK hbufcl hsucc

/-! ## (b) Closedness of the marks -/

/-- Lower bounds at a rational pair pass to the limit (rational-pair convergence). -/
theorem o1pers_ratPair_ge_of_frequently {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    {q q' : Fin d → ℚ}
    (hrat : Tendsto (fun k => M k (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')) atTop
      (𝓝 (M' (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')))) {a : ℝ≥0∞}
    (h : ∃ᶠ k in atTop, a ≤ M k (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')) :
    a ≤ M' (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q') :=
  isClosed_Ici.mem_of_frequently_of_tendsto h hrat

/-- **Upper bounds on internal distances in a compact set pass to the limit** (the contrapositive of Lemma
13.22(1), `S17.eventually_compactLower`, at two singletons). -/
theorem o1pers_internal_le_of_frequently {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    (hepi : Tendsto (fun k => o1cfgEpi (M k)) atTop (𝓝 (o1cfgEpi M'))) {K : Set (Space d)}
    (hK : IsCompact K) (x y : K) {v : ℝ≥0∞}
    (h : ∃ᶠ k in atTop, (M k).toExtMetric.internal K (x, y) ≤ v) :
    M'.toExtMetric.internal K (x, y) ≤ v := by
  by_contra hlt
  push Not at hlt
  have hxK : ({(x : Space d)} : Set (Space d)) ⊆ K := singleton_subset_iff.mpr x.2
  have hyK : ({(y : Space d)} : Set (Space d)) ⊆ K := singleton_subset_iff.mpr y.2
  have hinf (N : LSCMetric (Space d)) :
      (⨅ (x' : ({(x : Space d)} : Set (Space d))) (y' : ({(y : Space d)} : Set (Space d))),
        N.toExtMetric.internal K (⟨x', hxK x'.2⟩, ⟨y', hyK y'.2⟩)) = N.toExtMetric.internal K (x, y) := by
    apply le_antisymm
    · exact (iInf_le _ (⟨(x : Space d), mem_singleton _⟩ : ({(x : Space d)} : Set (Space d)))).trans
        (iInf_le _ (⟨(y : Space d), mem_singleton _⟩ : ({(y : Space d)} : Set (Space d))))
    · refine le_iInf fun x' => le_iInf fun y' => ?_
      have hx' : (⟨x', hxK x'.2⟩ : K) = x := Subtype.ext x'.2
      have hy' : (⟨y', hyK y'.2⟩ : K) = y := Subtype.ext y'.2
      rw [hx', hy']
  have hev := S17.eventually_compactLower (o1pers_metricEpi hepi) hK isCompact_singleton
    isCompact_singleton hxK hyK (a := v) (a' := v) (by rw [hinf M']; exact hlt) le_rfl
  obtain ⟨k, hk1, hk2⟩ := (h.and_eventually hev).exists
  rw [hinf (M k)] at hk2
  exact absurd hk1 (not_le.mpr hk2)

/-- **N4.5(b): the menu witness of Lemma 13.30 is closed** under configuration convergence. If infinitely many
configurations carry a witness `O1Wit (y k).A (y k).B Mreg a L` with endpoints in the finite rational menu `menu`, and
`Mreg` is compact, then the limit carries one at `(a', L')` for every `a' < a` and `L < L'` (`a > 0`). -/
theorem o1pers_wit_closed {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {Mreg : Set (Space d)} (hM : IsCompact Mreg) (menu : Finset ((Fin d → ℚ) × (Fin d → ℚ)))
    {a L a' L' : ℝ} (ha0 : 0 < a) (ha : a' < a) (hL : L < L')
    (h : ∃ᶠ k in atTop, ∃ W : O1Wit (y k).A (y k).B.toExtMetric Mreg a L, (W.qm, W.qp) ∈ menu) :
    ∃ W : O1Wit yinf.A yinf.B.toExtMetric Mreg a' L', (W.qm, W.qp) ∈ menu := by
  classical
  -- one menu pair carries witnesses infinitely often
  obtain ⟨pr, hpr, hfreq⟩ : ∃ pr ∈ menu, ∃ᶠ k in atTop,
      ∃ W : O1Wit (y k).A (y k).B.toExtMetric Mreg a L, (W.qm, W.qp) = pr := by
    by_contra hno
    push Not at hno
    have hall : ∀ᶠ k in atTop, ∀ pr ∈ menu,
        ∀ W : O1Wit (y k).A (y k).B.toExtMetric Mreg a L, (W.qm, W.qp) ≠ pr :=
      (Filter.eventually_all_finset menu).mpr fun pr hpr => hno pr hpr
    obtain ⟨k, ⟨W, hW⟩, hk⟩ := (h.and_eventually hall).exists
    exact hk _ hW W rfl
  obtain ⟨k₀, W₀, hW₀⟩ := hfreq.exists
  have hqm : HigherDimLFPP.ratPt pr.1 ∈ Mreg := by rw [← hW₀]; exact W₀.hqm
  have hqp : HigherDimLFPP.ratPt pr.2 ∈ Mreg := by rw [← hW₀]; exact W₀.hqp
  -- the global lower bound at the rational pair
  have hlow : ENNReal.ofReal a ≤ yinf.A (HigherDimLFPP.ratPt pr.1, HigherDimLFPP.ratPt pr.2) := by
    refine o1pers_ratPair_ge_of_frequently (hconv.2.2.1 pr.1 pr.2) (hfreq.mono fun k hk => ?_)
    obtain ⟨W, hW⟩ := hk
    rw [← congrArg Prod.fst hW, ← congrArg Prod.snd hW]
    exact W.hlow.le
  -- the internal upper bound in the compact region
  have hup : yinf.B.toExtMetric.internal Mreg (⟨_, hqm⟩, ⟨_, hqp⟩) ≤ ENNReal.ofReal L := by
    refine o1pers_internal_le_of_frequently hconv.2.1 hM ⟨_, hqm⟩ ⟨_, hqp⟩ (hfreq.mono fun k hk => ?_)
    obtain ⟨W, hW⟩ := hk
    show internalEDist ((y k).B.toExtMetric.pt '' Mreg) ((y k).B.toExtMetric.pt (HigherDimLFPP.ratPt pr.1))
      ((y k).B.toExtMetric.pt (HigherDimLFPP.ratPt pr.2)) ≤ _
    rw [← congrArg Prod.fst hW, ← congrArg Prod.snd hW]
    exact W.hpath.le
  have hL0 : 0 < L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le W₀.hpath)
  refine ⟨⟨pr.1, pr.2, hqm, hqp, ?_, ?_⟩, hpr⟩
  · exact hup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hL0.trans hL)).mpr hL)
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha0).mpr ha) hlow

/-- **N4.5(b), exit tests (Lemma 13.30, 4115–4117):** a lower bound `c ≤ B(q, z)` for all `z` in an open set `U`
(`q` rational) at infinitely many configurations passes to the limit, given the limit's rational density at
nonsingular points. -/
theorem o1pers_openInf_ge_of_frequently {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ)
    (q : Fin d → ℚ) {U : Set (Space d)} (hU : IsOpen U) {c : ℝ≥0∞}
    (h : ∃ᶠ k in atTop, ∀ z ∈ U, c ≤ (y k).B (HigherDimLFPP.ratPt q, z)) :
    ∀ z ∈ U, c ≤ yinf.B (HigherDimLFPP.ratPt q, z) := by
  intro z hz
  by_contra hlt
  push Not at hlt
  -- a rational point of `U` intrinsically close to `z`
  obtain ⟨q', hq'U, hq'lt⟩ : ∃ q' : Fin d → ℚ, HigherDimLFPP.ratPt q' ∈ U ∧
      yinf.B (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q') < c := by
    by_cases hzq : z = HigherDimLFPP.ratPt q
    · subst hzq
      exact ⟨q, hz, hlt⟩
    · have hns : yinf.B.toExtMetric.Nonsingular z :=
        ⟨HigherDimLFPP.ratPt q, Ne.symm hzq, by
          show yinf.B.toExtMetric (z, HigherDimLFPP.ratPt q) < ⊤
          rw [yinf.B.toExtMetric.comm]
          exact hlt.trans_le le_top⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
      obtain ⟨gap, hgap, hgaplt⟩ : ∃ θ : ℝ≥0∞, 0 < θ ∧
          yinf.B (HigherDimLFPP.ratPt q, z) + θ < c := by
        obtain ⟨θ, hθ, hθlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hlt
        exact ⟨θ, by exact_mod_cast hθ, hθlt⟩
      obtain ⟨q', hq'd, hq'B⟩ := hdens z hns r hr gap hgap
      refine ⟨q', hball (Metric.mem_ball.mpr hq'd), ?_⟩
      calc yinf.B (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')
          ≤ yinf.B (HigherDimLFPP.ratPt q, z) + yinf.B (z, HigherDimLFPP.ratPt q') :=
            yinf.B.toExtMetric.triangle _ _ _
        _ < yinf.B (HigherDimLFPP.ratPt q, z) + gap :=
            ENNReal.add_lt_add_left (hlt.trans_le le_top).ne hq'B
        _ < c := hgaplt
  -- rational-pair convergence contradicts the approximants' lower bound
  have hev : ∀ᶠ k in atTop, (y k).B (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q') < c :=
    (hconv.2.2.2.1 q q').eventually (gt_mem_nhds hq'lt)
  obtain ⟨k, hk1, hk2⟩ := (h.and_eventually hev).exists
  exact absurd (hk1 _ hq'U) (not_le.mpr hk2)

/-! ## (c) Closedness of eligibility -/

/-- A finite Weyl distance inside `S` forces both endpoints into `S`. -/
theorem o1pers_weyl_mem {X : Type*} [PseudoEMetricSpace X] {w : X → ℝ} {S : Set X} {x y : X}
    (h : HigherDimLQGMetric.weylDistOn w S x y ≠ ⊤) : x ∈ S ∧ y ∈ S := by
  by_contra hno
  apply h
  unfold HigherDimLQGMetric.weylDistOn
  refine le_antisymm le_top (le_iInf fun P => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hS => ?_)
  exact absurd ⟨h0 ▸ hS ⟨le_rfl, zero_le_one⟩, h1 ▸ hS ⟨zero_le_one, le_rfl⟩⟩ hno

/-- The arm metric `A[K]` at two points of `K` is the internal distance in `K`. -/
theorem o1pers_armMetric_eq (A : LSCMetric (Space d)) (K : Set (Space d)) (x y : K) :
    A.toExtMetric.weightedDistOn (fun _ => 1) K ((x : Space d), (y : Space d)) =
      A.toExtMetric.internal K (x, y) := by
  rw [show ((x : Space d), (y : Space d)) = ((x : Space d), (y : Space d)) from rfl,
    ExtMetric.weightedDistOn_const A.toExtMetric K one_pos x y, ENNReal.ofReal_one, one_mul]

/-- **N4.5(c), the arm speed bound**: if a code satisfies the speed bound `L` for the arm metric `A_k[K]` for
infinitely many `k` and `K` is compact, it satisfies it for the limit's arm metric. -/
theorem o1pers_armSpeed_closed {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    (hepi : Tendsto (fun k => o1cfgEpi (M k)) atTop (𝓝 (o1cfgEpi M'))) {K : Set (Space d)}
    (hK : IsCompact K) (P : ℝ → Space d) (L : ℝ≥0)
    (h : ∃ᶠ k in atTop, Appendix.MetricSpeedBound
      (fun x y => (M k).toExtMetric.weightedDistOn (fun _ => 1) K (x, y)) P L 0 1) :
    Appendix.MetricSpeedBound (fun x y => M'.toExtMetric.weightedDistOn (fun _ => 1) K (x, y)) P L 0 1 := by
  intro s hs t ht
  obtain ⟨k₀, hk₀⟩ := h.exists
  have hfin : (M k₀).toExtMetric.weightedDistOn (fun _ => 1) K (P s, P t) ≠ ⊤ :=
    ((hk₀ s hs t ht).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨⟨us, husK, hus⟩, ⟨ut, hutK, hut⟩⟩ := o1pers_weyl_mem hfin
  have hus' : us = P s := hus
  have hut' : ut = P t := hut
  have hsK : P s ∈ K := hus' ▸ husK
  have htK : P t ∈ K := hut' ▸ hutK
  have heq (N : LSCMetric (Space d)) := o1pers_armMetric_eq N K ⟨P s, hsK⟩ ⟨P t, htK⟩
  show M'.toExtMetric.weightedDistOn (fun _ => 1) K (P s, P t) ≤ _
  rw [heq M']
  refine o1pers_internal_le_of_frequently hepi hK ⟨P s, hsK⟩ ⟨P t, htK⟩ (h.mono fun k hk => ?_)
  rw [← heq (M k)]
  exact hk s hs t ht

/-- **N4.5(c): R4-a's unit eligibility at a fixed pair is closed.** If the pair `PQ` is eligible
(`θ.El`, ends in `A0`, `A1`, the speed bound of both codes for the arm metric `A[θ.K]`) for infinitely many
configurations' `A`, and `θ.K` is compact, it is eligible for the limit's `A`. -/
theorem o1pers_eligible_closed {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (θ : T18PDc3bArmData d) (hK : IsCompact θ.K) (PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d))
    (h : ∃ᶠ k in atTop, PQ ∈ θ.base.El ∧
      T18PDc3bArm (fun x z => (y k).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 PQ.1 ∧
      T18PDc3bArm (fun x z => (y k).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1
        (t18pdc3bRev PQ.2)) :
    PQ ∈ θ.base.El ∧
      T18PDc3bArm (fun x z => yinf.A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 PQ.1 ∧
      T18PDc3bArm (fun x z => yinf.A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1
        (t18pdc3bRev PQ.2) := by
  obtain ⟨k₀, hEl, ⟨h1a, h1b, -⟩, ⟨h2a, h2b, -⟩⟩ := h.exists
  refine ⟨hEl, ⟨h1a, h1b, ?_⟩, ⟨h2a, h2b, ?_⟩⟩
  · exact o1pers_armSpeed_closed hconv.1 hK _ _ (h.mono fun k hk => hk.2.1.2.2)
  · exact o1pers_armSpeed_closed hconv.1 hK _ _ (h.mono fun k hk => hk.2.2.2.2)

/-- **N4.5(c), joint form (Lemma 13.21, 3745–3746: "a uniform limit of admissible arms satisfies (13.17) for
`D`")**: the speed bound for the arm metric `M[K]`, `K` compact, passes along a convergent metric sequence, codes
converging pointwise on `[0, 1]`, and converging clocks. -/
theorem o1pers_armSpeed_closed_joint {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    (hepi : Tendsto (fun k => o1cfgEpi (M k)) atTop (𝓝 (o1cfgEpi M'))) {K : Set (Space d)}
    (hK : IsCompact K) {Pk : ℕ → ℝ → Space d} {P : ℝ → Space d}
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun k => Pk k s) atTop (𝓝 (P s)))
    {Lk : ℕ → ℝ≥0} {L : ℝ≥0} (hL : Tendsto Lk atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, Appendix.MetricSpeedBound
      (fun x y => (M k).toExtMetric.weightedDistOn (fun _ => 1) K (x, y)) (Pk k) (Lk k) 0 1) :
    Appendix.MetricSpeedBound (fun x y => M'.toExtMetric.weightedDistOn (fun _ => 1) K (x, y)) P L 0 1 := by
  intro s hs t ht
  -- the approximants' points lie in `K`, hence so do the limit points
  have hmemK : ∃ᶠ k in atTop, Appendix.MetricSpeedBound
      (fun x y => (M k).toExtMetric.weightedDistOn (fun _ => 1) K (x, y)) (Pk k) (Lk k) 0 1 ∧
      Pk k s ∈ K ∧ Pk k t ∈ K := h.mono fun k hk => ⟨hk, by
    have hfin : (M k).toExtMetric.weightedDistOn (fun _ => 1) K (Pk k s, Pk k t) ≠ ⊤ :=
      ((hk s hs t ht).trans_lt ENNReal.ofReal_lt_top).ne
    obtain ⟨⟨us, husK, hus⟩, ⟨ut, hutK, hut⟩⟩ := o1pers_weyl_mem hfin
    have hus' : us = Pk k s := hus
    have hut' : ut = Pk k t := hut
    exact ⟨hus' ▸ husK, hut' ▸ hutK⟩⟩
  have hsK : P s ∈ K := hK.isClosed.mem_of_frequently_of_tendsto (hmemK.mono fun _ hk => hk.2.1) (hP s hs)
  have htK : P t ∈ K := hK.isClosed.mem_of_frequently_of_tendsto (hmemK.mono fun _ hk => hk.2.2) (hP t ht)
  -- the arm metric is the constrained speed infimum, jointly lower semicontinuous
  set F : Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) → ℝ≥0∞ :=
    fun p => Appendix.constrainedSpeedInf (fun x y => p.1 (x, y)) K p.2.1 p.2.2 with hFdef
  have hEval : LowerSemicontinuous (fun p : Appendix.EpigraphFun (Space d × Space d) × (Space d × Space d) =>
      p.1 (p.2.1, p.2.2)) := Appendix.EpigraphFun.lowerSemicontinuous_eval
  have hF : LowerSemicontinuous F :=
    Appendix.lowerSemicontinuous_constrainedSpeedInf (fun (D : Appendix.EpigraphFun (Space d × Space d)) x y =>
      D (x, y)) hEval hK
  have hFeq (N : LSCMetric (Space d)) {x z : Space d} (hx : x ∈ K) (hz : z ∈ K) :
      N.toExtMetric.weightedDistOn (fun _ => 1) K (x, z) = F (o1cfgEpi N, (x, z)) := by
    rw [o1pers_armMetric_eq N K ⟨x, hx⟩ ⟨z, hz⟩]
    exact (S17.constrainedSpeedInf_eq_internal N.toExtMetric K ⟨x, hx⟩ ⟨z, hz⟩).symm
  show M'.toExtMetric.weightedDistOn (fun _ => 1) K (P s, P t) ≤ _
  rw [hFeq M' hsK htK]
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv1, hv2⟩ := exists_between hlt
  have hlim : Tendsto (fun k => (o1cfgEpi (M k), (Pk k s, Pk k t))) atTop
      (𝓝 (o1cfgEpi M', (P s, P t))) := hepi.prodMk_nhds ((hP s hs).prodMk_nhds (hP t ht))
  have hev1 : ∀ᶠ k in atTop, v < F (o1cfgEpi (M k), (Pk k s, Pk k t)) := hlim.eventually (hF _ v hv2)
  have hclock : Tendsto (fun k => ENNReal.ofReal ((Lk k : ℝ) * dist s t)) atTop
      (𝓝 (ENNReal.ofReal ((L : ℝ) * dist s t))) :=
    ENNReal.tendsto_ofReal (((NNReal.continuous_coe.tendsto L).comp hL).mul_const _)
  have hev2 : ∀ᶠ k in atTop, ENNReal.ofReal ((Lk k : ℝ) * dist s t) < v := hclock.eventually (gt_mem_nhds hv1)
  obtain ⟨k, ⟨hk, hkK⟩, hk1, hk2⟩ := (hmemK.and_eventually (hev1.and hev2)).exists
  have hb : (M k).toExtMetric.weightedDistOn (fun _ => 1) K (Pk k s, Pk k t) ≤
      ENNReal.ofReal ((Lk k : ℝ) * dist s t) := hk s hs t ht
  rw [hFeq (M k) hkK.1 hkK.2] at hb
  exact absurd (hb.trans_lt hk2) (not_lt.mpr hk1.le)

/-- **N4.5(c), the eligible set is closed in the paper's sense** (Lemma 13.21): along a convergent configuration
sequence, a convergent sequence of code pairs eligible for infinitely many `(y k).A` has an eligible limit for
`yinf.A`, provided `θ.K` is compact and `θ.base.El`, `θ.A0`, `θ.A1` are closed (Definition 13.20's data: `K` a compact
collar, `A0, A1` closed; `El` Definition 13.20's class is closed, `t18d1r4r_isClosed_codeClass`). -/
theorem o1pers_eligible_closed_joint {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (θ : T18PDc3bArmData d) (hK : IsCompact θ.K) (hEl : IsClosed θ.base.El) (hA0 : IsClosed θ.A0)
    (hA1 : IsClosed θ.A1) {PQk : ℕ → S17.ArmCode (Space d) × S17.ArmCode (Space d)}
    {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d)} (hPQ : Tendsto PQk atTop (𝓝 PQ))
    (h : ∃ᶠ k in atTop, PQk k ∈ θ.base.El ∧
      T18PDc3bArm (fun x z => (y k).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 (PQk k).1 ∧
      T18PDc3bArm (fun x z => (y k).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1
        (t18pdc3bRev (PQk k).2)) :
    PQ ∈ θ.base.El ∧
      T18PDc3bArm (fun x z => yinf.A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 PQ.1 ∧
      T18PDc3bArm (fun x z => yinf.A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1
        (t18pdc3bRev PQ.2) := by
  -- one code passes
  have harm : ∀ {ck : ℕ → S17.ArmCode (Space d)} {c : S17.ArmCode (Space d)}, Tendsto ck atTop (𝓝 c) →
      (∃ᶠ k in atTop, T18PDc3bArm (fun x z => (y k).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z))
        θ.A0 θ.A1 (ck k)) →
      T18PDc3bArm (fun x z => yinf.A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 c := by
    intro ck c hc hfr
    have hpt : ∀ u : unitInterval, Tendsto (fun k => (ck k).1 u) atTop (𝓝 (c.1 u)) := fun u =>
      ((continuous_eval_const u).tendsto c.1).comp ((continuous_fst.tendsto c).comp hc)
    refine ⟨hA0.mem_of_frequently_of_tendsto (hfr.mono fun _ hk => hk.1) (hpt 0),
      hA1.mem_of_frequently_of_tendsto (hfr.mono fun _ hk => hk.2.1) (hpt 1), ?_⟩
    refine o1pers_armSpeed_closed_joint hconv.1 hK (Pk := fun k => IccExtend zero_le_one (ck k).1)
      (fun s _ => ?_) ?_ (hfr.mono fun _ hk => hk.2.2)
    · simp only [IccExtend_apply]
      exact hpt _
    · exact (continuous_real_toNNReal.tendsto c.2).comp ((continuous_snd.tendsto c).comp hc)
  refine ⟨hEl.mem_of_frequently_of_tendsto (h.mono fun _ hk => hk.1) hPQ,
    harm ((continuous_fst.tendsto PQ).comp hPQ) (h.mono fun _ hk => hk.2.1),
    harm ((t18d1r4r_continuous_rev.tendsto PQ.2).comp ((continuous_snd.tendsto PQ).comp hPQ))
      (h.mono fun _ hk => hk.2.2)⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1pers_bits_tendsto
#print axioms PositiveQMetric.o1pers_finDet_isClosed
#print axioms PositiveQMetric.o1pers_bits_closed_limit
#print axioms PositiveQMetric.o1pers_cfg_bits_limit
#print axioms PositiveQMetric.o1pers_cfg_bits_limit_law
#print axioms PositiveQMetric.o1pers_allArm_limit
#print axioms PositiveQMetric.o1pers_ratPair_ge_of_frequently
#print axioms PositiveQMetric.o1pers_internal_le_of_frequently
#print axioms PositiveQMetric.o1pers_wit_closed
#print axioms PositiveQMetric.o1pers_openInf_ge_of_frequently
#print axioms PositiveQMetric.o1pers_weyl_mem
#print axioms PositiveQMetric.o1pers_armMetric_eq
#print axioms PositiveQMetric.o1pers_armSpeed_closed
#print axioms PositiveQMetric.o1pers_eligible_closed
#print axioms PositiveQMetric.o1pers_armSpeed_closed_joint
#print axioms PositiveQMetric.o1pers_eligible_closed_joint
