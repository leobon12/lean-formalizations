import PositiveQMetric.S18.O1Pers
import PositiveQMetric.S18.O1N47Cfg
import PositiveQMetric.S18.O1AnnMeas
import PositiveQMetric.S15.T13ACM
import PositiveQMetric.S21.ShellQuantileCanonicalQ
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.S12.BridgedRealization

/-!
# O1-Pers, part 4: the limit facts of N4.7's assembly (`O1N47RegASAt`, `O1N47ClosedAt`, `O1N47LimRegAt`,
# `O1N47PersistAt` on `o1n47DataCfg`)

The assembly (`S18/O1N47Cfg.lean`, `o1n47_holds`) leaves four sets free: the limit event `EvLim`, the limit's
regularity `Reg`, the approximants' regularity `RegAS` and the strict certified set `GoodS`. This file chooses them
(coordinated with AUD-N / ruling Q74) and proves four of the five limit facts; the fifth, `O1N47CoreAt`, is N4.2's.

**The choices.**
* `EvLim := univ`. AUD-N (F3): the capped witness of `o1cfgEvent` is not what the construction consumes; the global
  marks reach the limit through `Reg` (the unconditional witness supply), not through the event. With `EvLim = univ`,
  N4.5(b) (`O1N47ClosedAt`) is immediate, and N4.2 becomes "every configuration of `Reg` has a strict certificate".
* `Reg σ β := o1persReg ∩ RegC σ β`: `o1persReg` is persistence's own limit regularity (bounded balls of both metrics,
  local intrinsic rational density of `B`), proved almost surely for every coupling (`o1persN47_limReg`); `RegC` is
  the construction's regularity (global marks, port menu, pendants, clipped successes, constants carried from the
  original pair, AUD-N §3.2), with its own N4.5(a) bound as hypothesis `hC`.
* `RegAS := o1persRegAS …`: `B` a length metric, bounded balls of `A` and `B`, comparability with the original pair's
  constants `(cs, Cs)` (Corollary 13.9, `S15.t13acm_pairCor139A`, transported by the placement), and the menu's
  connectors at the annuli with bit `true` — proved almost surely at every placement (`o1persN47_regAS`), the
  connectors from the named deterministic input `O1PersConnInput`.
* `GoodS Λ κ := o1persGoodS …`: the persistable certificate — `o1cfgGood`'s metric-free data (template, placement
  equalities, robust slack, carrier margin, chart bits), certificate constants inside the original pair's, O1-Pers's
  `O1PersCert` (finite rational anchors, exposed charts with retained annuli, room `κ`), and the limit's insertion data
  `InsLim` (the construction's port menu).

**Results.**
* `o1persN47_closed : O1N47ClosedAt` (no hypothesis);
* `o1persN47_regAS : O1N47RegASAt` (from `O1PersConnInput`);
* `o1persN47_limReg : O1N47LimRegAt` (from `RegC`'s own bound `hC`);
* `o1persN47_persist : O1N47PersistAt` (from the insertion input `O1PersN47InsInput` — Lemma 13.23's persistent
  port access for `InsLim` — and the menu geometry `hband`, `hIO`);
* `o1persN47_facts` — the four together; `o1persN47_limitAt` — `O1N47LimitAt` given N4.2's `O1N47CoreAt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

variable {d : ℕ}

/-! ## §1. The sets -/

/-- The contact pairs `(P(0), Q(1))` of unit eligibility. -/
def o1persContacts (A : LSCMetric (Space d)) (θ : T18PDc3bArmData d) : Set (Space d × Space d) :=
  (fun PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) => (PQ.1.1 0, PQ.2.1 1)) '' o1cfgEligible A θ

/-- **The approximants' regularity** (`RegAS`): `B` a length metric, bounded balls for `A` and `B`, comparability
with constants `(cs, Cs)`, and the menu's connectors at every annulus with bit `true`. -/
def o1persRegAS (inner outer : ℕ → RationalCube d) (work : ℕ → Set (Space d)) (C0 : ℝ≥0) (cs Cs : ℝ) :
    Set (O1Cfg d) :=
  {y | y.B.toExtMetric.IsLength ∧ MetricBallsBoundedInput y.A.toExtMetric ∧
    MetricBallsBoundedInput y.B.toExtMetric ∧ MetricComparable y.A.toExtMetric y.B.toExtMetric cs Cs ∧
    S11.B_ActualConnectorInput y.B.toExtMetric inner outer work (fun i => y.bit i = true) C0}

/-- **Persistence's limit regularity**: bounded balls for `A` and `B`, local intrinsic rational density of `B`. -/
def o1persReg : Set (O1Cfg d) :=
  {y | MetricBallsBoundedInput y.A.toExtMetric ∧ MetricBallsBoundedInput y.B.toExtMetric ∧
    LocalIntrinsicRationalDensityInput y.B.toExtMetric}

/-- The metric-free clauses of `O1CfgCertWith` (its first twenty conjuncts). -/
def O1PersCertFree (θ : T18PDc3bArmData d) (cert : WallCertificate (Space d)) : Prop :=
  cert.weight = ⇑θ.base.w.toContinuousMap ∧ cert.profile = θ.base.f ∧ cert.W = θ.base.W ∧
    cert.U = θ.base.U ∧ cert.Ui = θ.base.Ui ∧ cert.A = θ.base.A ∧ cert.b = θ.base.b ∧
    cert.c1 = θ.base.c1 ∧ cert.a = θ.base.a ∧ cert.buffers = θ.base.buffers ∧
    ENNReal.ofReal cert.ε₀ = θ.base.rInactive ∧ ENNReal.ofReal cert.rRest = θ.base.rGeneral ∧
    cert.outerWall.constraint ⊆ θ.base.B ∧ (∀ i, closure (cert.leafOuter i) ⊆ θ.base.B) ∧
    (∀ R s, closure (cert.cutOuter R s) ⊆ θ.base.B) ∧ cert.body ⊆ θ.base.B ∧ cert.L ⊆ θ.base.B ∧
    (∀ n i, Disjoint (θ.base.other n i) cert.W) ∧ (∀ n i, Disjoint (θ.base.other n i) cert.U) ∧
    0 ≤ cert.b

/-- **The strict (persistable) unit certified set** `GoodS Λ κ`: a `Λ`-bounded template, placed at unit scale, with a
certificate carrying `o1cfgGood`'s metric-free data, constants inside `(cs, Cs)`, O1-Pers's persistable data
`O1PersCert` (finite rational anchors, exposed charts whose annuli have bit `true`, room `κ`), and the limit's
insertion data `InsLim`. -/
def o1persGoodS (K₀ : T18C7Consts) (ann : ℕ → Space d × ℝ) (ξ c₁ : ℝ) (inner outer : ℕ → RationalCube d)
    (work : ℕ → Set (Space d)) (C0 : ℝ≥0) (cs Cs : ℝ)
    (InsLim : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop) (Λ κ : ℝ) : Set (O1Cfg d) :=
  {y | ∃ (τ : T18C7Consts × (T18O1Template d × Set (Space d))) (cert : WallCertificate (Space d)),
    O1TplBnd K₀ Λ τ ∧ O1PersCertFree (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1) cert ∧
    O1RobustSlack cert ξ (2 * κ) ∧
    {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
    O1CfgChartBits ann y.bit cert ∧
    0 < cert.cstar ∧ cert.cstar ≤ cs ∧ Cs ≤ cert.C ∧
    Nonempty (O1PersCert y.A y.B cert inner outer work (fun i => y.bit i = true) C0 κ) ∧
    InsLim y cert (o1certPlaceC7S ξ (fun _ => 1) c₁ τ 0 1)}

/-! ## §2. The named inputs -/

/-- **Named input: insertion persistence** (Lemma 13.23's persistent port access, with Lemma 13.25's insertion
transfer): along a convergent sequence with regular approximants and a regular limit, the limit's insertion data
`InsLim` for the certificate `cert` and the arm data `θ` gives the insertion clause of `Valid` for every late
approximant, for the approximant's own eligible contacts. -/
def O1PersN47InsInput (RegAS : Set (O1Cfg d)) (Reg : ℤ → ℝ → Set (O1Cfg d))
    (InsLim : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop) : Prop :=
  ∀ (σ : ℤ) (β : ℝ) (y : ℕ → O1Cfg d) (yinf : O1Cfg d), O1CfgConv y yinf →
    (∀ᶠ k in atTop, y k ∈ RegAS) → yinf ∈ Reg σ β →
    ∀ (cert : WallCertificate (Space d)) (θ : T18PDc3bArmData d), InsLim yinf cert θ →
      ∀ᶠ k in atTop, O1PersIns cert (y k).B (o1persContacts (y k).A θ)

/-- **Named input: the menu's connectors** (a deterministic region match): a successful menu annulus (`O1AnnSucc`,
at any unit) has the connector property of S11 on the cubes `inner i`, `outer i` and the working set `work i`. -/
def O1PersConnInput (ann : ℕ → Space d × ℝ) (E0 : Finset (Space d)) (a C₀ H : ℝ)
    (inner outer : ℕ → RationalCube d) (work : ℕ → Set (Space d)) (C0 : ℝ≥0) : Prop :=
  ∀ (M : ExtMetric (Space d)) (bit : ℕ → Bool),
    (∀ i, bit i = true → ∃ s : ℝ, O1AnnSucc M (ann i).1 (ann i).2
      ((fun e => (ann i).1 + (ann i).2 • e) '' (E0 : Set (Space d))) s a C₀ H) →
    S11.B_ActualConnectorInput M inner outer work (fun i => bit i = true) C0

/-! ## §3. Small lemmas -/

/-- Comparability with constants `(cs, Cs)` gives comparability with any wider constants. -/
theorem o1persN47_comparable_mono {A B : ExtMetric (Space d)} {cs Cs c C : ℝ}
    (h : MetricComparable A B cs Cs) (hc : 0 < c) (hcs : c ≤ cs) (hCs : Cs ≤ C) : MetricComparable A B c C :=
  ⟨hc, hcs.trans (h.constants_le.trans hCs), fun x y =>
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcs) zero_le).trans (h.lower x y), fun x y =>
    (h.upper x y).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCs) zero_le)⟩

/-- Comparability passes through a common pull-back and normalization. -/
theorem o1persN47_comparable_pull {M N : LSCMetric (Space d)} (φ : Space d ≃ₜ Space d) {u : ℝ} (hu : 0 < u)
    {cs Cs : ℝ} (h : MetricComparable M.toExtMetric N.toExtMetric cs Cs) :
    MetricComparable (o1cfgPull M φ u hu).toExtMetric (o1cfgPull N φ u hu).toExtMetric cs Cs :=
  ⟨h.lower_pos, h.constants_le, fun x y => by
    rw [o1cfgPull_apply, o1cfgPull_apply, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.lower _ _) zero_le, fun x y => by
    rw [o1cfgPull_apply, o1cfgPull_apply, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.upper _ _) zero_le⟩

/-- Bounded balls pass to `θ · M`, `θ > 0`. -/
theorem o1persN47_balls_smul {M : LSCMetric (Space d)} {θ : ℝ} (hθ : 0 < θ)
    (h : MetricBallsBoundedInput M.toExtMetric) : MetricBallsBoundedInput (o1limSmul θ M).toExtMetric := by
  intro x R hR
  have hne : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  refine (h x (R / ENNReal.ofReal θ) (ENNReal.div_lt_top hR.ne hne)).subset fun z hz => ?_
  have hz' : ENNReal.ofReal θ * M (x, z) ≤ R := by
    have := hz
    simp only [Set.mem_ofPred_eq] at this
    rwa [show (o1limSmul θ M).toExtMetric (x, z) = o1limSmul θ M (x, z) from rfl, o1limSmul_apply hθ] at this
  show M (x, z) ≤ R / ENNReal.ofReal θ
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hz'

/-- Bounded balls in the form of the recovery theorems. -/
theorem o1persN47_balls {M : LSCMetric (Space d)} (h : MetricBallsBoundedInput M.toExtMetric) (x : Space d) :
    Bornology.IsBounded {z : Space d | M (z, x) ≤ 1} := by
  have hset : {z : Space d | M (z, x) ≤ 1} = {z | M.toExtMetric (x, z) ≤ 1} :=
    Set.ext fun z => by
      change M.toExtMetric (z, x) ≤ 1 ↔ M.toExtMetric (x, z) ≤ 1
      rw [M.toExtMetric.comm z x]
  rw [hset]
  exact h x 1 ENNReal.one_lt_top

/-- Local intrinsic rational density in the form of the recovery theorems. -/
theorem o1persN47_dens {M : LSCMetric (Space d)} (h : LocalIntrinsicRationalDensityInput M.toExtMetric) :
    ∀ x : Space d, M.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ M (x, HigherDimLFPP.ratPt q) < θ := by
  intro x hx r hr θ hθ
  obtain ⟨η, hη, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ θ := by
    by_cases htop : θ = ∞
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨θ.toReal, ENNReal.toReal_pos hθ.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨q, hq, hqη⟩ := h (Metric.ball x r) Metric.isOpen_ball x (Metric.mem_ball_self hr) hx η hη
  refine ⟨q, Metric.mem_ball.mp hq, ?_⟩
  exact ((M.toExtMetric.le_internal (Metric.ball x r)
    (⟨x, Metric.mem_ball_self hr⟩, ⟨HigherDimLFPP.ratPt q, hq⟩)).trans_lt hqη).trans_le hηθ

/-- A configuration sequence shifted by `N` converges to the same limit. -/
theorem o1persN47_conv_shift {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (h : O1CfgConv y yinf) (N : ℕ) :
    O1CfgConv (fun k => y (k + N)) yinf :=
  ⟨h.1.comp (tendsto_add_atTop_nat N), h.2.1.comp (tendsto_add_atTop_nat N),
    fun q q' => (h.2.2.1 q q').comp (tendsto_add_atTop_nat N),
    fun q q' => (h.2.2.2.1 q q').comp (tendsto_add_atTop_nat N),
    fun i => (tendsto_add_atTop_nat N).eventually (h.2.2.2.2 i)⟩

/-- A tail property of the shifted sequence is a tail property of the sequence. -/
theorem o1persN47_unshift {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ k in atTop, P (k + N)) : ∀ᶠ k in atTop, P k := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨M + N, fun k hk => ?_⟩
  have := hM (k - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- A charted gate whose annuli have bit `true` in the limit is charted in every late configuration. -/
theorem o1persN47_annIn_eventually {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {ann : ℕ → Space d × ℝ} {outer hole J : Set (Space d)} (h : O1CfgAnnIn ann yinf.bit outer hole J) :
    ∀ᶠ k in atTop, O1CfgAnnIn ann (y k).bit outer hole J := by
  obtain ⟨N, idx, hN, hbit, hdisj, hgeo⟩ := h
  filter_upwards [o1pers_bits_eventually hconv idx hbit] with k hk
  exact ⟨N, idx, hN, hk, hdisj, hgeo⟩

/-- **The chart bits of a fixed certificate persist** (finitely many gates, finitely many annuli each). -/
theorem o1persN47_chartBits_eventually {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {ann : ℕ → Space d × ℝ} {cert : WallCertificate (Space d)} (h : O1CfgChartBits ann yinf.bit cert) :
    ∀ᶠ k in atTop, O1CfgChartBits ann (y k).bit cert := by
  have h1 : ∀ᶠ k in atTop, ∀ i, O1CfgAnnIn ann (y k).bit (cert.leafOuter i) (cert.leafHole i) (cert.leafJ i) :=
    Filter.eventually_all.mpr fun i => o1persN47_annIn_eventually hconv (h.1 i)
  have h2 : ∀ᶠ k in atTop, ∀ R s,
      O1CfgAnnIn ann (y k).bit (cert.cutOuter R s) (cert.cutHole R s) (cert.cutJ R s) :=
    Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s =>
      o1persN47_annIn_eventually hconv (h.2 R s)
  filter_upwards [h1, h2] with k hk1 hk2
  exact ⟨hk1, hk2⟩

/-- **The canonical a.s. facts** used here, for every canonical rule: length metric, bounded balls, local intrinsic
rational density (Proposition 12.7, transferred to every canonical rule, `xfer_canonical_of_realization'A`). -/
theorem o1persN47_canonical_ae (p : Parameters) (hQ : 0 < Q p) {M : Rule p} (hM : Canonical p M) :
    ∀ᵐ h ∂i11Law p, (M h).toExtMetric.IsLength ∧ MetricBallsBoundedInput (M h).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (M h).toExtMetric :=
  xfer_canonical_of_realization'A (s21sq_xferA_of_pos p hQ) hM
    (Q := fun _ N => N.toExtMetric.IsLength ∧ MetricBallsBoundedInput N.toExtMetric ∧
      LocalIntrinsicRationalDensityInput N.toExtMetric)
    fun _ ρ => ⟨ρ.lengthMetricInput (xfer_dim_pos p), ρ.metricBallsBoundedInput (xfer_dim_pos p),
      ρ.localIntrinsicRationalDensityInput (xfer_dim_pos p)⟩

/-- **The original pair's comparison constants** (Corollary 13.9, `S15.t13acm_pairCor139A`): almost surely
`cs · D ≤ E ≤ Cs · D`. -/
theorem o1persN47_comparable_ae (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) :
    ∃ cs Cs : ℝ, 0 < cs ∧ ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs := by
  obtain ⟨c₀, C₀, hc₀, hlow, hup, -⟩ := S15.t13acm_pairCor139A p (s21sq_xferA_of_pos p hQ)
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  refine ⟨c₀, max C₀ c₀, hc₀, ?_⟩
  filter_upwards [hlow.2, hup.2] with h hl hu
  exact ⟨hc₀, le_max_right _ _, fun x y => hl x y, fun x y => (hu x y).trans
    (by gcongr; exacts [le_max_left _ _, le_rfl])⟩

/-! ## §4. The four limit facts -/

section Facts

variable (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d))
  (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀)
  (inner outer : ℕ → RationalCube p.d) (work : ℕ → Set (Space p.d)) (C0 : ℝ≥0) (cs Cs : ℝ)

/-- **N4.5(b) with `EvLim = univ`** (no hypothesis). -/
theorem o1persN47_closed (Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ) :
    O1N47ClosedAt (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ) Reg RegAS GoodS η') :=
  fun _ _ _ _ _ _ _ _ _ _ => mem_univ _

/-- **The approximants' almost-sure regularity** (`O1N47RegASAt`) for `RegAS := o1persRegAS`: at every placement,
almost surely, the configuration's `B` is a length metric, both metrics have bounded balls (the configuration is the
rescaled canonical pair at a law-preserving image of the field, `o1cfg_placementInput`), the pair is comparable with
the original pair's constants (pulled back through the placement), and the connectors hold at every annulus with bit
`true` (`O1PersConnInput`, from the bits' meaning `o1cfgAt_bit`). -/
theorem o1persN47_regAS (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hann : ∀ i, 0 < (ann i).2)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (hconn : O1PersConnInput ann E0 a C₀ H inner outer work C0)
    (EvLim Reg : ℤ → ℝ → Set (O1Cfg p.d)) (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ) :
    O1N47RegASAt p D E c ARev pRev b₂ (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg
      (fun _ _ => o1persRegAS inner outer work C0 cs Cs) GoodS η') := by
  intro σ _ β _ j _ z
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hrdef
  set w : Space p.d := z + G.v (j + σ) with hwdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨θlo, θhi, hθlo, HP⟩ := o1cfg_placementInput p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H
    {r | 0 < r} (fun _ hr => hr) (o1annmeas_holds p hQ hE hEpre c a C₀ H)
  obtain ⟨T, D', E', θ, hT, hTlaw, hD'c, hE'c, hlo, -, -, hA, hB⟩ := HP r hr w
  have hθ : 0 < θ := hθlo.trans_le hlo
  have hcanT : ∀ {M : Rule p}, Canonical p M → ∀ᵐ h ∂i11Law p, (M (T h)).toExtMetric.IsLength ∧
      MetricBallsBoundedInput (M (T h)).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (M (T h)).toExtMetric := fun hM =>
    ae_of_ae_map hT.aemeasurable (by rw [hTlaw]; exact o1persN47_canonical_ae p hQ hM)
  show ∀ᵐ h ∂i11Law p, o1cfgAt p D E c ann E0 a C₀ H r w h ∈ o1persRegAS inner outer work C0 cs Cs
  filter_upwards [hA, hB, hcanT hD'c, hcanT hE'c, hcomp] with h hAh hBh hDh hEh hch
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hBh]; exact hEh.1
  · rw [hAh]; exact o1persN47_balls_smul hθ hDh.2.1
  · rw [hBh]; exact hEh.2.1
  · exact o1persN47_comparable_pull (o1cfgAff w r) (o1cfgPos_pos _) hch
  · exact hconn _ _ fun i hi => ⟨_, (o1cfgAt_bit p D E c ann E0 a C₀ H r w h i).mp hi⟩

/-- **N4.5(a) for `Reg := o1persReg ∩ RegC`** (`O1N47LimRegAt`): for every coupling of N4.4's shape the limit is in
`o1persReg` almost surely (the limit is `(θ·D∞(g), E∞(g))` with `D∞, E∞` canonical and `g` of law `i11Law`), so the
bound for `RegC` (`hC`, the construction's regularity) gives the bound for the intersection. -/
theorem o1persN47_limReg (hQ : 0 < Q p) (EvLim RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (RegC : ℤ → ℝ → Set (O1Cfg p.d))
    (GoodS : ℝ → ℝ → Set (O1Cfg p.d)) (η' : ℝ)
    (hC : O1N47LimRegAt p D E c ARev pRev b₂
      (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim RegC RegAS GoodS η')) :
    O1N47LimRegAt p D E c ARev pRev b₂ (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim
      (fun σ β => o1persReg ∩ RegC σ β) RegAS GoodS η') := by
  intro σ hσ β hβ js zs hjs Dinf Einf hDc hDp hEc hEp Ω mΩ P hP X g Y θ hXm hXlaw hgm hglaw hθ hae
  have h1 := hC σ hσ β hβ js zs hjs Dinf Einf hDc hDp hEc hEp Ω mΩ P hP X g Y θ hXm hXlaw hgm hglaw hθ hae
  have hcanG : ∀ {M : Rule p}, Canonical p M → ∀ᵐ ω ∂P, (M (g ω)).toExtMetric.IsLength ∧
      MetricBallsBoundedInput (M (g ω)).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (M (g ω)).toExtMetric := fun hM =>
    ae_of_ae_map hgm.aemeasurable (by rw [hglaw]; exact o1persN47_canonical_ae p hQ hM)
  have hreg : ∀ᵐ ω ∂P, Y ω ∈ (o1persReg : Set (O1Cfg p.d)) := by
    filter_upwards [hae, hcanG hDc, hcanG hEc] with ω hω hDω hEω
    refine ⟨?_, ?_, ?_⟩
    · rw [hω.1]; exact o1persN47_balls_smul hθ hDω.2.1
    · rw [hω.2.1]; exact hEω.2.1
    · rw [hω.2.1]; exact hEω.2.2
  have hnull : P {ω | Y ω ∈ (o1persReg : Set (O1Cfg p.d))}ᶜ = 0 := by
    rw [← ae_iff.mp hreg]; rfl
  have hset : {ω | Y ω ∈ (fun σ β => (o1persReg : Set (O1Cfg p.d)) ∩ RegC σ β) σ β} =
      {ω | Y ω ∈ RegC σ β} ∩ {ω | Y ω ∈ (o1persReg : Set (O1Cfg p.d))} :=
    Set.ext fun ω => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  show ENNReal.ofReal (1 - η') ≤ P {ω | Y ω ∈ (fun σ β => (o1persReg : Set (O1Cfg p.d)) ∩ RegC σ β) σ β}
  rw [hset, measure_inter_conull hnull]
  exact h1

/-- **N4.6 for the persistable certified set** (`O1N47PersistAt`): a limit configuration in `o1persGoodS Λ κ`
(regular, with eventually regular approximants) makes every late approximant a member of `o1cfgGood … Λ κ false` —
the same template and certificate, the approximant's own eligible contacts as `eX`. Validity is `o1pers_valid`
(lower tests by Lemma 13.22, routes by recovery between finite rational anchors, charts by the retained bits), on a
shifted tail where the approximants are regular; the chart bits persist (finitely many retained annuli); robust slack
and carrier margin do not see the metric; the insertion clause is the named input `hins`. -/
theorem o1persN47_persist (RegC : ℤ → ℝ → Set (O1Cfg p.d))
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop) (η' : ℝ)
    (hband : ∀ i, S11.B_band (inner i) (outer i) ⊆ work i)
    (hIO : ∀ i, closure (inner i).openSet ⊆ (outer i).openSet)
    (hins : O1PersN47InsInput (o1persRegAS inner outer work C0 cs Cs)
      (fun σ β => o1persReg ∩ RegC σ β) InsLim) :
    O1N47PersistAt (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      (fun σ β => o1persReg ∩ RegC σ β) (fun _ _ => o1persRegAS inner outer work C0 cs Cs)
      (o1persGoodS K₀ ann p.ξ.1 c₁ inner outer work C0 cs Cs InsLim) η') := by
  intro σ _ β _ y yinf Λ κ hconv hreg hReg _ hΛ hκ hcert
  obtain ⟨τ, cert, hTpl, hfree, hslack, hmargin, hbits, hcs0, hcs, hCs, ⟨pc⟩, hIns⟩ := hcert
  set θ := o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ τ 0 1 with hθdef
  refine ⟨Λ, κ, hΛ, hκ, ?_⟩
  obtain ⟨hRegA, hRegB, hRegD⟩ := hReg.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreg
  have hreg' : ∀ k, y (k + N) ∈ o1persRegAS inner outer work C0 cs Cs := fun k => hN (k + N) (by omega)
  have hconv' := o1persN47_conv_shift hconv N
  have hinsK := hins σ β (fun k => y (k + N)) yinf hconv' (Filter.Eventually.of_forall hreg') hReg cert θ hIns
  have hvalid := o1pers_valid hconv' cert inner outer work (fun i => i) C0 pc hband hIO
    (fun k => o1persN47_comparable_mono (hreg' k).2.2.2.1 hcs0 hcs hCs) (fun k => (hreg' k).2.2.2.2)
    (fun k => (hreg' k).1) (fun k x => o1persN47_balls (hreg' k).2.2.1 x) (o1persN47_balls hRegB)
    (o1persN47_dens hRegD) (fun k => o1persContacts (y (k + N)).A θ) hinsK
  have hbitsK := (tendsto_add_atTop_nat N).eventually (o1persN47_chartBits_eventually hconv hbits)
  refine o1persN47_unshift N ?_
  filter_upwards [hvalid, hbitsK] with k hk hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hfree
  have hcontA : Continuous (y (k + N)).A.toExtMetric.val :=
    (y (k + N)).A.continuous_val_of_bounded_balls fun x => o1persN47_balls (hreg' k).2.1 x
  refine ⟨τ, cert, o1persContacts (y (k + N)).A θ, hTpl, ?_, hslack, hmargin, hcontA, hb,
    fun h => absurd h (by decide)⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hk,
    ?_, fun PQ hPQ => ⟨PQ, hPQ, rfl⟩⟩
  rw [h1]
  exact (θ.base.w.toContinuousMap.continuous).comp hcontA

/-- **The four limit facts together** on `o1n47DataCfg` with `EvLim = univ`, `Reg = o1persReg ∩ RegC`,
`RegAS = o1persRegAS`, `GoodS = o1persGoodS`. -/
theorem o1persN47_facts (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hann : ∀ i, 0 < (ann i).2)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (hconn : O1PersConnInput ann E0 a C₀ H inner outer work C0)
    (hband : ∀ i, S11.B_band (inner i) (outer i) ⊆ work i)
    (hIO : ∀ i, closure (inner i).openSet ⊆ (outer i).openSet)
    (RegC : ℤ → ℝ → Set (O1Cfg p.d))
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop) (η' : ℝ)
    (hC : O1N47LimRegAt p D E c ARev pRev b₂ (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      RegC (fun _ _ => o1persRegAS inner outer work C0 cs Cs)
      (o1persGoodS K₀ ann p.ξ.1 c₁ inner outer work C0 cs Cs InsLim) η'))
    (hins : O1PersN47InsInput (o1persRegAS inner outer work C0 cs Cs)
      (fun σ β => o1persReg ∩ RegC σ β) InsLim) :
    let T := o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      (fun σ β => o1persReg ∩ RegC σ β) (fun _ _ => o1persRegAS inner outer work C0 cs Cs)
      (o1persGoodS K₀ ann p.ξ.1 c₁ inner outer work C0 cs Cs InsLim) η'
    O1N47RegASAt p D E c ARev pRev b₂ T ∧ O1N47ClosedAt T ∧ O1N47LimRegAt p D E c ARev pRev b₂ T ∧
      O1N47PersistAt T :=
  ⟨o1persN47_regAS p ann E0 a C₀ H ARev pRev b₂ c₁ G inner outer work C0 cs Cs hQ hD hDpre hE hEpre hc hann hcomp
      hconn _ _ _ _,
    o1persN47_closed p D E c ann E0 a C₀ H ARev b₂ c₁ G _ _ _ _,
    o1persN47_limReg p D E c ann E0 a C₀ H ARev pRev b₂ c₁ G hQ _ _ RegC _ η' hC,
    o1persN47_persist p D E c ann E0 a C₀ H ARev b₂ c₁ G inner outer work C0 cs Cs RegC InsLim η' hband hIO hins⟩

/-- **`O1N47LimitAt` from N4.2**: with the construction's `O1N47CoreAt` on the same data, the limit facts of the
assembly hold. -/
theorem o1persN47_limitAt (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hann : ∀ i, 0 < (ann i).2)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (hconn : O1PersConnInput ann E0 a C₀ H inner outer work C0)
    (hband : ∀ i, S11.B_band (inner i) (outer i) ⊆ work i)
    (hIO : ∀ i, closure (inner i).openSet ⊆ (outer i).openSet)
    (RegC : ℤ → ℝ → Set (O1Cfg p.d))
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop) (η' : ℝ)
    (hC : O1N47LimRegAt p D E c ARev pRev b₂ (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      RegC (fun _ _ => o1persRegAS inner outer work C0 cs Cs)
      (o1persGoodS K₀ ann p.ξ.1 c₁ inner outer work C0 cs Cs InsLim) η'))
    (hins : O1PersN47InsInput (o1persRegAS inner outer work C0 cs Cs)
      (fun σ β => o1persReg ∩ RegC σ β) InsLim)
    (hCore : O1N47CoreAt (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      (fun σ β => o1persReg ∩ RegC σ β) (fun _ _ => o1persRegAS inner outer work C0 cs Cs)
      (o1persGoodS K₀ ann p.ξ.1 c₁ inner outer work C0 cs Cs InsLim) η')) :
    O1N47LimitAt p D E c ARev pRev b₂ (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      (fun σ β => o1persReg ∩ RegC σ β) (fun _ _ => o1persRegAS inner outer work C0 cs Cs)
      (o1persGoodS K₀ ann p.ξ.1 c₁ inner outer work C0 cs Cs InsLim) η') := by
  obtain ⟨h1, h2, h3, h4⟩ := o1persN47_facts p ann E0 a C₀ H ARev pRev b₂ c₁ G inner outer work C0 cs Cs hQ hD hDpre
    hE hEpre hc hann hcomp hconn hband hIO RegC InsLim η' hC hins
  exact ⟨h1, h2, h3, hCore, h4⟩

end Facts

/-! ## §5. The connector input, proved for the cube menu

For a menu of rational cubes `m i` (centre `x_i`, radius `ρ_i`), take `ann i := (x_i, ρ_i)`, `inner := m`,
`outer i :=` the cube of radius `2ρ_i`, `work i := o1Work x_i ρ_i`. Then a successful annulus (`O1AnnSucc`, at any
unit `s`) has S11's connector with constant `C₀ + H/a`: an S11 arm is an O1 crossing (the cube frontiers are the
cubical levels `ρ` and `2ρ`), both arms reach one anchor (`O1AnnSucc`'s third clause), and the unit term `H·s` is
absorbed by the crossing test `a·s ≤ len`. -/

/-- The menu annuli of a family of rational cubes. -/
def o1persMenuAnn (m : ℕ → RationalCube d) : ℕ → Space d × ℝ :=
  fun i => (HigherDimLFPP.ratPt (m i).1, ((m i).2.1 : ℝ))

/-- The doubled cubes. -/
def o1persMenuOuter (m : ℕ → RationalCube d) : ℕ → RationalCube d :=
  fun i => ((m i).1, ⟨2 * (m i).2.1, mul_pos two_pos (m i).2.2⟩)

/-- The working sets of the menu annuli. -/
def o1persMenuWork (m : ℕ → RationalCube d) : ℕ → Set (Space d) :=
  fun i => o1Work (o1persMenuAnn m i).1 (o1persMenuAnn m i).2

/-- The open coordinate cube is the strict cubical ball. -/
theorem o1persN47_mem_obox_iff (x : Space d) {r : ℝ} (hr : 0 < r) (z : Space d) :
    z ∈ HigherDimLFPP.DGZ.obox x r ↔ cubicalRadius (z - x) < r := by
  unfold cubicalRadius
  rw [pi_norm_lt_iff hr]
  show (∀ i, |z i - x i| < r) ↔ _
  simp [Real.norm_eq_abs]

/-- The closed coordinate cube is the closed cubical ball. -/
theorem o1persN47_mem_cbox_iff (x : Space d) {r : ℝ} (hr : 0 ≤ r) (z : Space d) :
    z ∈ HigherDimLFPP.DGZ.cbox x r ↔ cubicalRadius (z - x) ≤ r := by
  unfold cubicalRadius
  rw [pi_norm_le_iff_of_nonneg hr]
  show (∀ i, |z i - x i| ≤ r) ↔ _
  simp [Real.norm_eq_abs]

/-- The frontier of a rational cube is its cubical level. -/
theorem o1persN47_frontier_level (c : RationalCube d) {z : Space d} (hz : z ∈ frontier c.openSet) :
    cubicalRadius (z - HigherDimLFPP.ratPt c.1) = (c.2.1 : ℝ) := by
  have hr : (0 : ℝ) < c.2.1 := by exact_mod_cast c.2.2
  rw [frontier, c.isOpen.interior_eq, c.closure_openSet_eq_closedSet] at hz
  have h1 := (o1persN47_mem_cbox_iff _ hr.le z).mp hz.1
  have h2 : ¬ cubicalRadius (z - HigherDimLFPP.ratPt c.1) < c.2.1 := fun h =>
    hz.2 ((o1persN47_mem_obox_iff _ hr z).mpr h)
  exact le_antisymm h1 (not_lt.mp h2)

/-- **An S11 arm of the cube annulus is an O1 crossing.** -/
theorem o1persN47_crosses_of_arm (m : ℕ → RationalCube d) (i : ℕ) {M : ExtMetric (Space d)} {P : ℝ → Space d}
    {u v : ℝ} (hP : S11.B_IsArm M (m i) (o1persMenuOuter m i) P u v) :
    O1Crosses M (o1persMenuAnn m i).1 (o1persMenuAnn m i).2 P u v := by
  obtain ⟨hc, hlen, hmaps, hends⟩ := hP
  have hr : (0 : ℝ) < (m i).2.1 := by exact_mod_cast (m i).2.2
  refine ⟨hc, hlen, fun t ht => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hmaps ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact h2 ((o1persN47_mem_obox_iff _ hr _).mpr hlt)
    · have h1' : P t ∈ HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt (m i).1) (2 * (m i).2.1 : ℚ) := h1
      have := (o1persN47_mem_cbox_iff _ (by exact_mod_cast (mul_pos two_pos (m i).2.2).le) _).mp h1'
      simpa [o1persMenuAnn] using this
  · have hlev := fun z (hz : z ∈ frontier (o1persMenuOuter m i).openSet) =>
      o1persN47_frontier_level (o1persMenuOuter m i) hz
    have hlev' := fun z (hz : z ∈ frontier (m i).openSet) => o1persN47_frontier_level (m i) hz
    simp only [o1persMenuOuter, Rat.cast_mul, Rat.cast_ofNat] at hlev
    rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hlev' _ ha, hlev _ hb⟩
    · exact Or.inr ⟨hlev' _ ha, hlev _ hb⟩

/-- The unit term is absorbed by the crossing test. -/
theorem o1persN47_unit_absorb {a H s : ℝ} (ha : 0 < a) (hH : 0 ≤ H) {L : ℝ≥0∞}
    (hcross : ENNReal.ofReal (a * s) ≤ L) : ENNReal.ofReal (H * s) ≤ ENNReal.ofReal (H / a) * L := by
  rcases le_or_gt s 0 with hs | hs
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hH hs)]
    exact zero_le
  · calc ENNReal.ofReal (H * s) = ENNReal.ofReal (H / a) * ENNReal.ofReal (a * s) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hH ha.le)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (H / a) * L := mul_le_mul_of_nonneg_left hcross zero_le

/-- **`O1PersConnInput` holds for the cube menu**, with connector constant `C₀ + H/a` (anchors `E0` nonempty,
`a > 0`, `C₀, H ≥ 0`). -/
theorem o1persN47_conn (m : ℕ → RationalCube d) (E0 : Finset (Space d)) (hE0 : E0.Nonempty) {a C₀ H : ℝ}
    (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) :
    O1PersConnInput (o1persMenuAnn m) E0 a C₀ H m (o1persMenuOuter m) (o1persMenuWork m)
      (Real.toNNReal (C₀ + H / a)) := by
  intro M bit hsucc i hi P R u v u' v' hP hR
  obtain ⟨s, hS1, -, hS3⟩ := hsucc i hi
  obtain ⟨e, he⟩ := hE0
  set q : Space d := (o1persMenuAnn m i).1 + (o1persMenuAnn m i).2 • e with hqdef
  have hq : q ∈ (fun e => (o1persMenuAnn m i).1 + (o1persMenuAnn m i).2 • e) '' (E0 : Set (Space d)) :=
    ⟨e, he, rfl⟩
  have hPc := o1persN47_crosses_of_arm m i hP
  have hRc := o1persN47_crosses_of_arm m i hR
  obtain ⟨t, ht, γ, hγS, hγL⟩ := hS3 P u v hPc q hq
  obtain ⟨t', ht', γ', hγ'S, hγ'L⟩ := hS3 R u' v' hRc q hq
  refine ⟨t, ht, t', ht', γ.trans γ'.symm, fun w => ?_, ?_⟩
  · have hmem : (γ.trans γ'.symm) w ∈ Set.range γ ∪ Set.range γ'.symm := by
      rw [← Path.trans_range]; exact ⟨w, rfl⟩
    rcases hmem with ⟨w', hw'⟩ | ⟨w', hw'⟩
    · rw [← hw']; exact hγS w'
    · rw [← hw', Path.symm_apply]; exact hγ'S _
  · rw [pathLength_trans, pathLength_symm]
    have hP1 := o1persN47_unit_absorb ha hH (hS1 P u v hPc)
    have hR1 := o1persN47_unit_absorb ha hH (hS1 R u' v' hRc)
    have hcoe : ((Real.toNNReal (C₀ + H / a) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C₀ + ENNReal.ofReal (H / a) := by
      rw [← ENNReal.ofReal_add hC₀ (div_nonneg hH ha.le)]; rfl
    rw [hcoe]
    calc pathLength γ + pathLength γ'
        ≤ (ENNReal.ofReal C₀ * M.len P u v + ENNReal.ofReal (H * s)) +
            (ENNReal.ofReal C₀ * M.len R u' v' + ENNReal.ofReal (H * s)) := add_le_add hγL hγ'L
      _ ≤ (ENNReal.ofReal C₀ * M.len P u v + ENNReal.ofReal (H / a) * M.len P u v) +
            (ENNReal.ofReal C₀ * M.len R u' v' + ENNReal.ofReal (H / a) * M.len R u' v') := by
          gcongr
      _ = (ENNReal.ofReal C₀ + ENNReal.ofReal (H / a)) * (M.len P u v + M.len R u' v') := by ring

/-- The menu's inner closed cube sits inside the doubled open cube. -/
theorem o1persN47_menu_IO (m : ℕ → RationalCube d) (i : ℕ) :
    closure (m i).openSet ⊆ (o1persMenuOuter m i).openSet := by
  have hr : (0 : ℝ) < (m i).2.1 := by exact_mod_cast (m i).2.2
  intro z hz
  rw [(m i).closure_openSet_eq_closedSet] at hz
  have h1 := (o1persN47_mem_cbox_iff _ hr.le z).mp hz
  have h2r : (0 : ℝ) < ((2 * (m i).2.1 : ℚ) : ℝ) := by exact_mod_cast mul_pos two_pos (m i).2.2
  show z ∈ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt (m i).1) ((2 * (m i).2.1 : ℚ) : ℝ)
  rw [o1persN47_mem_obox_iff _ h2r]
  push_cast
  linarith

/-- The menu's band lies in the working set `ρ/2 < |· − x| < 3ρ`. -/
theorem o1persN47_menu_band (m : ℕ → RationalCube d) (i : ℕ) :
    S11.B_band (m i) (o1persMenuOuter m i) ⊆ o1persMenuWork m i := by
  have hr : (0 : ℝ) < (m i).2.1 := by exact_mod_cast (m i).2.2
  rintro z ⟨h1, h2⟩
  have h1' : z ∈ HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt (m i).1) ((2 * (m i).2.1 : ℚ) : ℝ) := h1
  have h2r : (0 : ℝ) ≤ ((2 * (m i).2.1 : ℚ) : ℝ) := by exact_mod_cast (mul_pos two_pos (m i).2.2).le
  have hup := (o1persN47_mem_cbox_iff _ h2r z).mp h1'
  have hlo : ¬ cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) < (m i).2.1 := fun h =>
    h2 ((o1persN47_mem_obox_iff _ hr z).mpr h)
  push_cast at hup
  push Not at hlo
  show (m i).2.1 / 2 < cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) ∧
    cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) < 3 * ((m i).2.1 : ℝ)
  constructor <;> linarith

/-- **The four limit facts for the cube menu**, with the connector input discharged. -/
theorem o1persN47_facts_menu (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (m : ℕ → RationalCube p.d) (E0 : Finset (Space p.d)) (hE0 : E0.Nonempty)
    {a C₀ H : ℝ} (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (cs Cs : ℝ)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (RegC : ℤ → ℝ → Set (O1Cfg p.d))
    (InsLim : O1Cfg p.d → WallCertificate (Space p.d) → T18PDc3bArmData p.d → Prop) (η' : ℝ)
    (hC : O1N47LimRegAt p D E c ARev pRev b₂ (o1n47DataCfg p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G
      (fun _ _ => univ) RegC
      (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
      (o1persGoodS K₀ (o1persMenuAnn m) p.ξ.1 c₁ m (o1persMenuOuter m) (o1persMenuWork m)
        (Real.toNNReal (C₀ + H / a)) cs Cs InsLim) η'))
    (hins : O1PersN47InsInput
      (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
      (fun σ β => o1persReg ∩ RegC σ β) InsLim) :
    let T := o1n47DataCfg p D E c (o1persMenuAnn m) E0 a C₀ H ARev b₂ c₁ G (fun _ _ => univ)
      (fun σ β => o1persReg ∩ RegC σ β)
      (fun _ _ => o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
      (o1persGoodS K₀ (o1persMenuAnn m) p.ξ.1 c₁ m (o1persMenuOuter m) (o1persMenuWork m)
        (Real.toNNReal (C₀ + H / a)) cs Cs InsLim) η'
    O1N47RegASAt p D E c ARev pRev b₂ T ∧ O1N47ClosedAt T ∧ O1N47LimRegAt p D E c ARev pRev b₂ T ∧
      O1N47PersistAt T :=
  o1persN47_facts p (o1persMenuAnn m) E0 a C₀ H ARev pRev b₂ c₁ G m (o1persMenuOuter m) (o1persMenuWork m)
    (Real.toNNReal (C₀ + H / a)) cs Cs hQ hD hDpre hE hEpre hc (fun i => by
      show (0 : ℝ) < ((m i).2.1 : ℝ); exact_mod_cast (m i).2.2) hcomp
    (o1persN47_conn m E0 hE0 ha hC₀ hH) (o1persN47_menu_band m) (o1persN47_menu_IO m) RegC InsLim η' hC hins

end PositiveQMetric

#print axioms PositiveQMetric.o1persN47_comparable_mono
#print axioms PositiveQMetric.o1persN47_comparable_pull
#print axioms PositiveQMetric.o1persN47_balls_smul
#print axioms PositiveQMetric.o1persN47_balls
#print axioms PositiveQMetric.o1persN47_dens
#print axioms PositiveQMetric.o1persN47_conv_shift
#print axioms PositiveQMetric.o1persN47_unshift
#print axioms PositiveQMetric.o1persN47_annIn_eventually
#print axioms PositiveQMetric.o1persN47_chartBits_eventually
#print axioms PositiveQMetric.o1persN47_canonical_ae
#print axioms PositiveQMetric.o1persN47_comparable_ae
#print axioms PositiveQMetric.o1persN47_closed
#print axioms PositiveQMetric.o1persN47_regAS
#print axioms PositiveQMetric.o1persN47_limReg
#print axioms PositiveQMetric.o1persN47_persist
#print axioms PositiveQMetric.o1persN47_facts
#print axioms PositiveQMetric.o1persN47_limitAt
#print axioms PositiveQMetric.o1persN47_mem_obox_iff
#print axioms PositiveQMetric.o1persN47_mem_cbox_iff
#print axioms PositiveQMetric.o1persN47_frontier_level
#print axioms PositiveQMetric.o1persN47_crosses_of_arm
#print axioms PositiveQMetric.o1persN47_unit_absorb
#print axioms PositiveQMetric.o1persN47_conn
#print axioms PositiveQMetric.o1persN47_menu_IO
#print axioms PositiveQMetric.o1persN47_menu_band
#print axioms PositiveQMetric.o1persN47_facts_menu
