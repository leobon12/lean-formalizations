import PositiveQMetric.S18.O1N47bCode
import PositiveQMetric.S18.O1Pers
import PositiveQMetric.S18.O1PersRoute
import PositiveQMetric.S18.O1FrameWit

/-!
# O1-N47b, part 2: the passage tools of the limit step (AUD-N F3, F4, ruling Q74)

Three deterministic or measure-theoretic tools that the limit step of Lemma 13.28's uniformity uses, each proved:

* **`o1n47b_passage` (reverse Fatou along N4.4's coupling, no measurability).** If every approximant's configuration
  fails a set `SK` with probability `≤ ε`, and `SK` passes to `S` under `O1CfgConv` (infinitely many approximants in
  `SK`, all of them in an almost-sure set `RA` ⇒ the limit in `S`), the limit fails `S` with probability `≤ ε`.
  This is how the limit gets **the original pair's constants** (AUD-N F3: the bounds are those of the pair `(D, E)`
  at its own levels, not of the limit pair).
* **The global marks pass** (`o1n47b_marks_closed`). Lemma 13.30's witnesses (13.22) from a FINITE rational menu
  at unit scale, in a finite list of patterns of compact regions (`O1N47bWitData`), are closed under `O1CfgConv`
  at every relaxation `a' < a`, `L' > L` (O1-Pers's `o1pers_wit_closed`, copied here as `o1n47b_wit_closed`, with
  a pigeonhole on the patterns).
* **Persistence of a code** (`o1n47b_persist`, N4.6 for codes). A code whose certificate is a persistable certificate
  of the limit (O1-Pers's `O1PersCert`: room `κ`, finite rational anchors, exposed charts on retained annuli, for any
  annulus family `(inner, outer, work)` coded into the bits by `code`) puts
  every late approximant in the code's set, from O1-Pers's `o1pers_valid` and the approximants' regularity, the
  limit's bounded balls and rational density, and the insertion clause for the approximants' eligible contacts.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Reverse Fatou along a coupling -/

/-- **Passage to the limit along a coupling** (the closed-set half of the portmanteau theorem, for almost-sure
`O1CfgConv`; only continuity from below of the outer measure is used, nothing is assumed measurable). -/
theorem o1n47b_passage {d : ℕ} {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (μ : Measure F) (X : ℕ → Ω → F) (hX : ∀ k, AEMeasurable (X k) P) (hlaw : ∀ k, P.map (X k) = μ)
    (cfg : ℕ → F → O1Cfg d) (Y : Ω → O1Cfg d) (RA SK S : Set (O1Cfg d))
    (hae : ∀ᵐ ω ∂P, O1CfgConv (fun k => cfg k (X k ω)) (Y ω) ∧ ∀ k, cfg k (X k ω) ∈ RA)
    (hclosed : ∀ (y : ℕ → O1Cfg d) (yinf : O1Cfg d), O1CfgConv y yinf → (∀ k, y k ∈ RA) →
      (∃ᶠ k in atTop, y k ∈ SK) → yinf ∈ S)
    {ε : ℝ≥0∞} (hk : ∀ k, μ {h | cfg k h ∉ SK} ≤ ε) : P {ω | Y ω ∉ S} ≤ ε := by
  set B : ℕ → Set Ω := fun m => {ω | ∀ k, m ≤ k → cfg k (X k ω) ∉ SK} with hBdef
  have hmono : Monotone B := fun m m' hmm' ω hω k hk => hω k (hmm'.trans hk)
  have hsub : {ω | Y ω ∉ S} ≤ᵐ[P] (⋃ m, B m : Set Ω) := by
    filter_upwards [hae] with ω hω hY
    have hnf : ¬ ∃ᶠ k in atTop, cfg k (X k ω) ∈ SK := fun hf => hY (hclosed _ _ hω.1 hω.2 hf)
    rw [not_frequently] at hnf
    obtain ⟨m, hm⟩ := eventually_atTop.1 hnf
    exact mem_iUnion.2 ⟨m, fun k hk => hm k hk⟩
  calc P {ω | Y ω ∉ S} ≤ P (⋃ m, B m) := measure_mono_ae hsub
    _ = ⨆ m, P (B m) := hmono.measure_iUnion
    _ ≤ ε := iSup_le fun m => by
      calc P (B m) ≤ P (X m ⁻¹' {h | cfg m h ∉ SK}) := measure_mono fun ω hω => hω m le_rfl
        _ ≤ P.map (X m) {h | cfg m h ∉ SK} := Measure.le_map_apply (hX m) _
        _ = μ {h | cfg m h ∉ SK} := by rw [hlaw m]
        _ ≤ ε := hk m

/-- An almost-sure property of the law of `g` fails with `P`-probability `0` along `g` (outer measure). -/
theorem o1n47b_law_null {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (μ : Measure F) (g : Ω → F) (hg : AEMeasurable g P) (hlaw : P.map g = μ) {S : Set F}
    (hS : ∀ᵐ h ∂μ, h ∈ S) : P {ω | g ω ∉ S} = 0 := by
  have h0 : μ {h | h ∉ S} = 0 := ae_iff.1 hS
  refine nonpos_iff_eq_zero.1 ?_
  calc P {ω | g ω ∉ S} = P (g ⁻¹' {h | h ∉ S}) := rfl
    _ ≤ P.map g {h | h ∉ S} := Measure.le_map_apply hg _
    _ = 0 := by rw [hlaw]; exact h0

/-! ## §2. Global marks from a finite rational menu, and their passage -/

/-! The next three lemmas are a copy of O1-Pers's `o1pers_ratPair_ge_of_frequently`,
`o1pers_internal_le_of_frequently` and `o1pers_wit_closed` (`S18/O1PersLimit.lean`, untracked when this file was
written), so that this file depends on committed modules only. -/

/-- Lower bounds at a rational pair pass to the limit (rational-pair convergence). -/
theorem o1n47b_ratPair_ge_of_frequently {d : ℕ} {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    {q q' : Fin d → ℚ}
    (hrat : Tendsto (fun k => M k (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')) atTop
      (𝓝 (M' (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')))) {a : ℝ≥0∞}
    (h : ∃ᶠ k in atTop, a ≤ M k (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')) :
    a ≤ M' (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q') :=
  isClosed_Ici.mem_of_frequently_of_tendsto h hrat

/-- **Upper bounds on internal distances in a compact set pass to the limit** (the contrapositive of Lemma
13.22(1), `S17.eventually_compactLower`, at two singletons). -/
theorem o1n47b_internal_le_of_frequently {d : ℕ} {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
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
theorem o1n47b_wit_closed {d : ℕ} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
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
    refine o1n47b_ratPair_ge_of_frequently (hconv.2.2.1 pr.1 pr.2) (hfreq.mono fun k hk => ?_)
    obtain ⟨W, hW⟩ := hk
    rw [← congrArg Prod.fst hW, ← congrArg Prod.snd hW]
    exact W.hlow.le
  -- the internal upper bound in the compact region
  have hup : yinf.B.toExtMetric.internal Mreg (⟨_, hqm⟩, ⟨_, hqp⟩) ≤ ENNReal.ofReal L := by
    refine o1n47b_internal_le_of_frequently hconv.2.1 hM ⟨_, hqm⟩ ⟨_, hqp⟩ (hfreq.mono fun k hk => ?_)
    obtain ⟨W, hW⟩ := hk
    show internalEDist ((y k).B.toExtMetric.pt '' Mreg) ((y k).B.toExtMetric.pt (HigherDimLFPP.ratPt pr.1))
      ((y k).B.toExtMetric.pt (HigherDimLFPP.ratPt pr.2)) ≤ _
    rw [← congrArg Prod.fst hW, ← congrArg Prod.snd hW]
    exact W.hpath.le
  have hL0 : 0 < L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le W₀.hpath)
  refine ⟨⟨pr.1, pr.2, hqm, hqp, ?_, ?_⟩, hpr⟩
  · exact hup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hL0.trans hL)).mpr hL)
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha0).mpr ha) hlow

/-- **Witness data of the amplified Lemma 13.30 at unit scale** (4132–4140 with 4249–4266): `K` patterns of `N`
regions each, Lemma 13.30's constants `a, L` per region, the common ratio `c₀`, and a finite menu of rational
endpoint pairs (the paper's "common finite rational menu of local strict low-ratio witnesses", 4094–4095). -/
structure O1N47bWitData (d N : ℕ) where
  K : ℕ
  Mreg : Fin K → Fin N → Set (Space d)
  a : Fin K → Fin N → ℝ
  L : Fin K → Fin N → ℝ
  c₀ : ℝ
  menu : Finset ((Fin d → ℚ) × (Fin d → ℚ))

/-- **Good witness data**: ratio `0 < c₀ < c₁` (4136–4140), compact regions inside the unit trial shell (at the unit
placement `t18o1Pt 0 1`, the form of `O1CfgMarks`), pairwise disjoint in every pattern, `a > 0`, `L ≤ c₀ a`. -/
structure O1N47bWitOK {d N : ℕ} (c₁ : ℝ) (W : O1N47bWitData d N) : Prop where
  c₀_pos : 0 < W.c₀
  c₀_lt : W.c₀ < c₁
  compact : ∀ s i, IsCompact (W.Mreg s i)
  a_pos : ∀ s i, 0 < W.a s i
  ratio : ∀ s i, W.L s i ≤ W.c₀ * W.a s i
  shell : ∀ s i, W.Mreg s i ⊆ t18o1Pt 0 1 '' o1pShell 1 (7 / 4)
  disj : ∀ s, Pairwise fun i j => Disjoint (W.Mreg s i) (W.Mreg s j)

/-- **Global marks** of a metric pair `(A, B)` (roles `(D, E)`): some pattern has, in each of its `N` regions, a
witness (13.22) of Lemma 13.30 — internal `B`-distance `< L` in the region, global `A`-distance `> a` — with
endpoints in the menu. -/
def O1N47bMarks {d N : ℕ} (W : O1N47bWitData d N) (A B : LSCMetric (Space d)) : Prop :=
  ∃ s, ∀ i, ∃ w : O1Wit A B.toExtMetric (W.Mreg s i) (W.a s i) (W.L s i), (w.qm, w.qp) ∈ W.menu

/-- **Relaxed global marks** (the form that passes to a limit): some pattern has, in each region and at every
relaxation `a' < a`, `L' > L`, a menu witness. -/
def O1N47bMarksLim {d N : ℕ} (W : O1N47bWitData d N) (A B : LSCMetric (Space d)) : Prop :=
  ∃ s, ∀ i, ∀ a' < W.a s i, ∀ L', W.L s i < L' →
    ∃ w : O1Wit A B.toExtMetric (W.Mreg s i) a' L', (w.qm, w.qp) ∈ W.menu

/-- **The global marks pass to the limit** (N4.5(a) for the marks, AUD-N §3.2): if infinitely many configurations
carry menu marks, the limit carries relaxed menu marks (pigeonhole on the finitely many patterns, then O1-Pers's
`o1n47b_wit_closed` in each region). -/
theorem o1n47b_marks_closed {d N : ℕ} {W : O1N47bWitData d N} {c₁ : ℝ} (hW : O1N47bWitOK c₁ W)
    {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (h : ∃ᶠ k in atTop, O1N47bMarks W (y k).A (y k).B) : O1N47bMarksLim W yinf.A yinf.B := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin W.K, ∃ᶠ k in atTop, ∀ i,
      ∃ w : O1Wit (y k).A (y k).B.toExtMetric (W.Mreg s i) (W.a s i) (W.L s i), (w.qm, w.qp) ∈ W.menu := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    have hall := Filter.eventually_all.2 hno
    obtain ⟨k, ⟨s, hk⟩, hk'⟩ := (h.and_eventually hall).exists
    exact hk' s hk
  exact ⟨s, fun i a' ha' L' hL' =>
    o1n47b_wit_closed hconv (hW.compact s i) W.menu (hW.a_pos s i) ha' hL' (hs.mono fun k hk => hk i)⟩

/-! ## §3. Persistence of a code (N4.6 for codes, from O1-Pers) -/

/-- **The eligible contacts of a unit configuration** for a code's unit label: the contact pairs `(P(0), Q(1))` of the
pairs of `o1cfgEligible A`. -/
def o1n47bEligX {d : ℕ} (ξ c₁ : ℝ) (k : O1N47bCode d) (A : LSCMetric (Space d)) : Set (Space d × Space d) :=
  (fun PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) => (PQ.1.1 0, PQ.2.1 1)) ''
    o1cfgEligible A (o1certPlaceC7S ξ (fun _ => 1) c₁ k.τ 0 1)

/-- **N4.6 for a code** (`o1pers_valid` and the code's pinning): a code whose certificate is a persistable
certificate of the limit (`O1PersCert` with charts on annuli whose bits are `true` in the limit) puts every late
configuration in the code's set, given the approximants' comparability (with the code's constants), connector input
on the annuli with bit `true`, length property, bounded balls and continuous `A`-coordinate map; the limit's bounded
balls and rational density at nonsingular points; and the insertion clause for the approximants' eligible contacts
(S17's port-menu persistence). -/
theorem o1n47b_persist {d : ℕ} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf) (ξ c₁ : ℝ)
    (k : O1N47bCode d) (hpin : O1MeasPin (o1certPlaceC7S ξ (fun _ => 1) c₁ k.τ 0 1) k.cert)
    {A : Type*} (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ) (C0 : ℝ≥0)
    {κ : ℝ} (pc : O1PersCert yinf.A yinf.B k.cert inner outer work (fun a => yinf.bit (code a) = true) C0 κ)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hcomp : ∀ n, MetricComparable (y n).A.toExtMetric (y n).B.toExtMetric k.cert.cstar k.cert.C)
    (hconnK : ∀ n, S11.B_ActualConnectorInput (y n).B.toExtMetric inner outer work
      (fun a => (y n).bit (code a) = true) C0)
    (hLen : ∀ n, (y n).B.toExtMetric.IsLength)
    (hballs : ∀ n (x : Space d), Bornology.IsBounded {z : Space d | (y n).B (z, x) ≤ 1})
    (hcont : ∀ n, Continuous (y n).A.toExtMetric.val)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {z : Space d | yinf.B (z, x) ≤ 1})
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ)
    (hins : ∀ᶠ n in atTop, O1PersIns k.cert (y n).B (o1n47bEligX ξ c₁ k (y n).A)) :
    ∀ᶠ n in atTop, y n ∈ o1n47bCodeSet ξ c₁ k := by
  have hv := o1pers_valid hconv k.cert inner outer work code C0 pc hband hIO hcomp hconnK hLen
    hballs hbounded hdens (fun n => o1n47bEligX ξ c₁ k (y n).A) hins
  filter_upwards [hv] with n hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hpin
  have hwc : Continuous k.cert.weight :=
    Real.continuous_exp.comp (continuous_const.mul k.cert.profile_continuous)
  exact ⟨⟨o1n47bEligX ξ c₁ k (y n).A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, hn, hwc.comp (hcont n), fun PQ hPQ => ⟨PQ, hPQ, rfl⟩⟩, hcont n⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1n47b_passage
#print axioms PositiveQMetric.o1n47b_law_null
#print axioms PositiveQMetric.o1n47b_marks_closed
#print axioms PositiveQMetric.o1n47b_persist
