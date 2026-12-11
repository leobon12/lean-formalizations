import PositiveQMetric.S18.O16C7Allowed
import PositiveQMetric.S18.O16C7Builder
import PositiveQMetric.S18.O16C7Recount
import PositiveQMetric.S18.O16C7Gaps
import PositiveQMetric.S18.O17Loc
import PositiveQMetric.S18.O1CertS
import PositiveQMetric.S18.O1C7F
import PositiveQMetric.S18.EIngrEscG
import PositiveQMetric.S18.O16SpanMeas
import PositiveQMetric.S18.T18ShellConn

/-!
# C7 revision 4 (QAUDIT-9 §M, ruling Q70): field 4's list of open inputs, the (E)/(O) feed

Revision 4 of field 4 keeps every landed C7 statement and changes the two producers revision 3 lacked
(AUD-KT-1 F1, AUD-KT-2). Both are now landed:

* **(E)**, the builder premise's escape shell, from §M2's GLOBAL mesoscopic event (`S18/EIngrEscG.lean`:
  `escGB_holds`, `c7EscG_escapeShellB`). Here: `Ex`'s member `c7EscGEventB` at `pUp/288` (`c7r4Ex`,
  `c7r4Ex_real_le`, `c7r4_r3share`, `c7r4_hEx_escG`).
* **(O)**, O17's occupation event, from the window `t18o17ShellWin` inside the working predicate
  (`S18/O17Loc.lean`: `t18WorkC7o`, `o3c7o_holds`, `o17loc_marginal`, `o17loc_occ_of_shellWin`,
  `o17loc_order`). Here: the five-part per-label budget `c7r4_workO_marginal_union` / `c7r4_goodLevel`
  and `hbadW` by O4 (`c7r4_hbadW`).
* `c7r4_premEO`: both conjuncts (E) and (O) of the C7 builder premise at the selected labels of one
  realization (revision 3's unfed conjuncts).

**The list** `T18F4ObligationsC7d` has exactly the inputs still unproved: `O1CertSConstructInputAll p`.
B5 (O1C7's finite template family) is derived (`T18F4ObligationsC7d.o1F`, landed `o1c7F_of_construct`);
(E) and (O) are landed (`.escGB`, `.o3o`).

**The assembly** `T18F4O16C7d p := 0 < Q p → T18F4ObligationsC7d p → T12F4RecordDataC7d p` is stated and
consumed (`s18_asm5PairPredecessorField_of_obligationsC7d`) but NOT proved: its deterministic layer
(selection at C7, label/grid design, the builder's template hypotheses, the ledger instantiation, the
constants) is not in Lean for any record version (report `planning/reports/O16C7-R4.md`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! (E) is landed (`S18/EIngrEscG.lean`: `escG_holds`, `escGB_holds`, `c7EscGEventB`,
`c7EscG_escapeShellB`) and (O) is landed (`S18/O17Loc.lean`: `t18WorkC7o`, `T18F4O3C7o`, `o3c7o_holds`,
`o17loc_marginal`, `o17loc_occ_of_work`, `o17loc_order`); this file uses those names. -/

/-! ## §3. The revision-4 list -/

/-- **Field 4's revision-4 list** (QAUDIT-9 §M6, ruling Q70, orchestrator addenda of 12-11): exactly
the inputs still unproved — only Lemma 13.28's certificate input `O1CertSConstructInputAll`.
Derived from it or landed: B5 (O1C7's finite template family, `T18F4ObligationsC7d.o1F`, landed
`o1c7F_of_construct`); (E) (`T18F4ObligationsC7d.escGB`, landed `escGB_holds`); (O)'s locality with
null-measurability (`T18F4ObligationsC7d.o3o`, landed `o3c7o_holds`) and its marginal (landed
`o17loc_marginal`; five parts `c7r4_workO_marginal_union`). -/
structure T18F4ObligationsC7d (p : Parameters) : Prop where
  /-- Lemma 13.28's certificate input. -/
  o1 : O1CertSConstructInputAll p

/-- **B5 derived**: O1C7 with its finite template family exposed, from the certificate input
(the landed `o1c7F_of_construct`). -/
theorem T18F4ObligationsC7d.o1F {p : Parameters} (h : T18F4ObligationsC7d p) : T18F4O1C7F p :=
  o1c7F_of_construct p h.o1

/-- O1C7 itself (drop the periodicity). -/
theorem T18F4ObligationsC7d.o1C7 {p : Parameters} (h : T18F4ObligationsC7d p) : T18F4O1C7 p :=
  h.o1F.toO1C7

/-- (E) with the bounded-balls null set absorbed (landed, no hypothesis). -/
theorem T18F4ObligationsC7d.escGB {p : Parameters} (_h : T18F4ObligationsC7d p) : T18F4EscGB p :=
  escGB_holds p

/-- (O): the combined predicate is local, with null-measurability (landed, no hypothesis). -/
theorem T18F4ObligationsC7d.o3o {p : Parameters} (_h : T18F4ObligationsC7d p) : T18F4O3C7o p :=
  o3c7o_holds p

/-! ## §4. The per-label marginal of the combined predicate: five parts at `q₀/5` (§M3) -/

/-- **The combined predicate's marginal from its five parts** (deterministic union bound, §M3's
per-label budget): C7's four parts (`c7r_work_marginal_union` at `4q₀/5`) and O17's window, each at
`q₀/5`. -/
theorem c7r4_workO_marginal_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (z : Space p.d) (j : ℤ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hev : i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 5))
    (henv : i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤
      ENNReal.ofReal (q₀ / 5))
    (hcr₁ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
      (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 5))
    (hcr₂ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
      (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 5))
    (hwin : i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
      ENNReal.ofReal (q₀ / 5)) :
    i11Law p {h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j} ≤ ENNReal.ofReal q₀ := by
  have e : 4 * q₀ / 5 / 4 = q₀ / 5 := by ring
  have h4 := c7r_work_marginal_union p D E c aH aO K Θ z j (q₀ := 4 * q₀ / 5) (by positivity)
    (by rw [e]; exact hev) (by rw [e]; exact henv) (by rw [e]; exact hcr₁) (by rw [e]; exact hcr₂)
  have hsub : {h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j} ⊆
      {h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
        {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} := by
    intro h hh
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    exact hh ⟨hno.1, hno.2⟩
  calc i11Law p {h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j}
      ≤ i11Law p _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (4 * q₀ / 5) + ENNReal.ofReal (q₀ / 5) :=
        (measure_union_le _ _).trans (add_le_add h4 hwin)
    _ = ENNReal.ofReal q₀ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **The good levels of the combined predicate** contain every level where all five parts are
`≤ q₀/5` at every centre (`t18pdbGoodLevels` is the per-level marginal). -/
theorem c7r4_goodLevel (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (j : ℤ)
    (h5 : ∀ z : Space p.d,
      i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 5) ∧
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal (q₀ / 5) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 5) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 5) ∧
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal (q₀ / 5)) :
    j ∈ t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j) :=
  fun z => c7r4_workO_marginal_union p D E c aH aO K Θ Cga M₀ z j hq₀ (h5 z).1 (h5 z).2.1
    (h5 z).2.2.1 (h5 z).2.2.2.1 (h5 z).2.2.2.2

/-! ## §5. `hbadW` at the combined predicate (O4 on the landed `o3c7o_holds`) -/

/-- **`hbadW` for `Work := t18WorkC7o`** (§M3, §M4 item 4): O4's `q₀` at O3C7's annulus pair (fixed by
the box constants `a_f, b_f` of `K₀`, before `M₀`), then for every `K` agreeing with `K₀` on the box,
every contract-satisfying template family and every `Cga, M₀`, the record's working-label failure
`≤ pUp/48`. -/
theorem c7r4_hbadW (p : Parameters) (hQ : 0 < Q p) (K₀ : T18C7Consts) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        K.a_f = K₀.a_f → K.b_f = K₀.b_f →
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        ∀ (Cga : ℝ) (M₀ : ℕ) (pUp : ℝ), 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c)
            (fun h z j => t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j)
            (t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j))
            AUp Lcap ρ ε R) ≤ pUp / 48 := by
  have ha : 0 < K₀.a_f / 128 := by have := K₀.h_af; positivity
  have hab : K₀.a_f / 128 < 64 * (Real.sqrt p.d * K₀.b_f + 1) := by
    have h1 := K₀.h_band.1
    have h2 : 0 ≤ Real.sqrt p.d * K₀.b_f := mul_nonneg (Real.sqrt_nonneg _)
      (by linarith [K₀.h_band.2.2.1])
    nlinarith
  obtain ⟨q₀, hq₀, H⟩ := o16c7_hbadW_of_local p hQ ha hab
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H⟩ := H D E hD hDpre hE hEpre c hc hprof
  refine ⟨AH₀, hAH₀, fun AUp hAUp aH aO K Θ haf hbf hctr Cga M₀ pUp hpUp Lcap ρ hρ => ?_⟩
  have hloc := o3c7o_holds p hQ hD hDpre hE hEpre c aH aO K Θ hctr Cga M₀
  rw [haf, hbf] at hloc
  exact H AUp hAUp _ hloc pUp hpUp Lcap ρ hρ

/-! ## §6. `Ex` with the EscG member (§M2): six members at `pUp/288` -/

/-- **Revision 4's `Ex`** (§M2, orchestrator addendum): revision 3's five members and the global escape
event at `2·mE` with the bounded-balls null set absorbed (`c7EscGEventB`). -/
def c7r4Ex (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ : ℕ)
    (εc AHν AHpc : ℝ) (N : ℕ) (B₀ ν θ₀ mE ε R : ℝ) : Set (Distribution p.d) :=
  c7r3Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R ∪
    c7EscGEventB p D c ν θ₀ (2 * mE) ε R

/-- **The budget of `c7r4Ex`** (§M2): revision 3's five members at `pUp/288` (`c7r3Ex_real_le` at
`5·pUp/6`) and the EscG member at `pUp/288`: total `pUp/48`. -/
theorem c7r4Ex_real_le (p : Parameters) (D : Rule p)
    (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ : ℕ) (εc AHν AHpc : ℝ) (N : ℕ)
    (B₀ ν θ₀ mE ε R pUp : ℝ)
    (h3 : (i11Law p).real (c7r3Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R) ≤
      5 * pUp / 6 / 48)
    (hG : (i11Law p).real (c7EscGEventB p D c ν θ₀ (2 * mE) ε R) ≤ pUp / 288) :
    (i11Law p).real (c7r4Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ν θ₀ mE ε R) ≤
      pUp / 48 := by
  calc (i11Law p).real (c7r4Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ν θ₀ mE ε R)
      ≤ (i11Law p).real (c7r3Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R) +
          (i11Law p).real (c7EscGEventB p D c ν θ₀ (2 * mE) ε R) := measureReal_union_le _ _
    _ ≤ pUp / 48 := by linarith

/-- **The five revision-3 members at `pUp/288` give `c7r3Ex`'s share `5·pUp/6/48`** (`c7r3Ex_real_le`
at `5·pUp/6`, whose members are at `5·pUp/6/240 = pUp/288`). -/
theorem c7r4_r3share (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ)
    (n₁ n₂ N₁ N₂ : ℕ) (εc AHν AHpc : ℝ) (N : ℕ) (B₀ ε R pUp : ℝ)
    (hMac : (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 288)
    (hShell : (i11Law p).real (t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R) ≤ pUp / 288)
    (hChain : (i11Law p).real (t18ExChainD p D c εc AHν N ε R) ≤ pUp / 288)
    (hLo : (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) ≤ pUp / 288)
    (hPC : (i11Law p).real (o9pcEvent p D c εc AHpc N 1 ε R) ≤ pUp / 288) :
    (i11Law p).real (c7r3Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R) ≤
      5 * pUp / 6 / 48 := by
  have e : pUp / 288 = 5 * pUp / 6 / 240 := by ring
  rw [e] at hMac hShell hChain hLo hPC
  exact c7r3Ex_real_le p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R (5 * pUp / 6) hMac hShell
    hChain hLo hPC

/-- **The EscG member at the record's budget** (§M4 items 1, 6; landed `escGB_holds`): at `θ₀ > 0`, a
`ν₀` (depending on `p, θ₀` only); for every `ν < ν₀` and `mE`, an `ε₀` below which the member is
`≤ pUp/288` at every `R`. -/
theorem c7r4_hEx_escG (p : Parameters) (hQ : 0 < Q p) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1 ∧ ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, I11RescalingProfile p E c → ∀ ν : ℝ, 0 < ν → ν < ν₀ →
      ∀ mE pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (c7EscGEventB p D c ν θ₀ (2 * mE) ε R) ≤ pUp / 288 := by
  obtain ⟨ν₀, hν₀, hν₀1, H⟩ := escGB_holds p hQ θ₀ hθ₀
  exact ⟨ν₀, hν₀, hν₀1, fun hD hDpre hE hEpre c hc ν hν hνν mE pUp hpUp =>
    H hD hDpre hE hEpre c hc ν hν hνν (2 * mE) (pUp / 288) (by positivity)⟩

/-! ## §7. (E) and (O) at the selected labels (one realization) -/

/-- **The builder premise's (E) and (O) at the selected labels** (§M2's link `c7EscG_escapeShellB` and
§M3's link `o17loc_occ_of_shellWin` at one realization): `ω` in `D`'s good field, off `c7EscGEventB` at
`2·mE`; a bin `b` (so `q_b ≤ ε^{θ₀}`); labels in the band `ρ(z_i) ≤ 2R`, with `8 r_i ≤ meso`, the bin's
unit ceiling `u_i ≤ 2q_b·u_R(0)`, and the combined predicate at each label; O17's constants with
`AHo/q^{n₀} ≤ K.Hm`, `K.βm ≤ β`. These are the conjuncts (E) and (O) of `T18CoreBuilderPremC7pc`
(revision 3's unfed conjuncts, AUD-KT-2). -/
theorem c7r4_premEO {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} (hc : ∀ r, 0 ≤ c r) {aH aO : ℝ}
    {K : T18C7Consts} {Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d} {Cga : ℝ} {M₀ : ℕ}
    {ν θ₀ mE ε R B₀ AHo : ℝ} {nc J : ℕ} {b : ℕ × Fin nc × Fin J × ℕ} {ω : Distribution p.d}
    (hg : ω ∈ s18GoodField p D)
    (hω : ω ∉ c7EscGEventB p D c ν θ₀ (2 * mE) ε R) (hmE : 0 ≤ mE) (hε : 0 < ε) (hR : 0 < R)
    (hb : b ∈ assemblyBins nc J B₀ θ₀ ε) (S0 : Finset (T18C4Lab p.d))
    (hband : ∀ i ∈ S0, cubicalRadius i.1 ≤ 2 * R)
    (hrad : ∀ i ∈ S0, 8 * t18c4radR i ≤ t18MesoRadius R (c7Nν ε ν))
    (hbin : ∀ i ∈ S0, i11RawUnit p c (t18c4radR i) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω)
    (hWork : ∀ i ∈ S0, t18WorkC7o p D E c aH aO K Θ Cga M₀ ω i.1 i.2.1)
    (hC : 0 ≤ Cga) (hAHo : 0 ≤ AHo) (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm)
    (hβ : K.βm ≤ t18o17β Cga) :
    c7EscapeShell p D c ν mE ε R ω S0 ∧
      ∀ i ∈ S0, ω ∈ c7OccEvent p D c K AHo i.1 (t18c4radR i) := by
  have hU : ∀ r z, 0 ≤ i11RawUnit p c r z ω := fun r z => mul_nonneg (hc r) (Real.exp_pos _).le
  refine ⟨c7EscG_escapeShellB hg hω hmE hε hR (hc R) hb S0 hband hrad hbin, fun i hi => ?_⟩
  exact o17loc_occ_of_shellWin hg.2.2 hC (t18c4radR_pos i) (hU _ _) hAHo (hWork i hi).2 hHm hβ

/-! ## §8. The assembly's statement (open) and the field from it -/

/-- **O16C7d, the real assembly** (QAUDIT-9 §M6's target; NOT "recount → field", AUD-KT-1 F4): from the
revision-4 list, the C7d record data at T1's collar menus. Not proved, and not reachable on this
route (finding F6, §29): C7d's `hlabCR`/`hlabLCV` assume the density of the profile levels of ALL
thresholds, while the certificate at the record's own `b₂` gives only that threshold's levels. The
proved assembly is `o16c7e_holds` (§32) into the record C7e (profile levels per threshold), and field 4
follows from it (`o16c7e_field`); see `planning/reports/O16C7-R4.md`. -/
def T18F4O16C7d (p : Parameters) : Prop :=
  0 < Q p → T18F4ObligationsC7d p → T12F4RecordDataC7d p

/-- **The field from the list and the assembly** (`s18_asm5PairPredecessorField_of_recordDataC7d` with
the span event's null-measurability `o16_spanClauseNullMeas_holds`). -/
theorem s18_asm5PairPredecessorField_of_obligationsC7d (p : Parameters) (hQ : 0 < Q p)
    (H : T18F4ObligationsC7d p) (hA : T18F4O16C7d p) : S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_recordDataC7d p hQ (o16_spanClauseNullMeas_holds p) (hA hQ H)

/-! ## §9. A cycle in revision 4's constants (the check §M4 item 1 asked for)

The heavy bin's unit ceiling (`t18pdc3c_separatedHeavyBin_of_d3a`'s `hwin`,
`(Cw/(1+Cw))^n·Lcap ≤ aH·ε^{θ₀}`) and the C7 builder's window (`T18F4O13C7bVH`'s `hwin`,
`2·meso + 3εR ≤ r₁R/bw^{N ε}`) read the SAME D3a depth `(N ε, n ε)`: the premise's label conjunct is
`T18PDc3aLabelAt … Cw bw (r₁ R) (N ε) (n ε) …`. Since `meso > ε^ν R/1024`, the builder caps
`N ε ≤ (ν log ε⁻¹ + log(512 r₁))/log bw`, so the ceiling forces `θ₀ ≤ ν·log((1+Cw)/Cw)/log bw`
(`c7r4_window_cycle`). EscG (landed `escG_holds`) needs `ν < ν₀(θ₀) = min 1 (θ₀/(4β))`. Both together
force `4β·log bw < log((1+Cw)/Cw)` (`c7r4_window_cycle_escG`), a relation between O10's shell constants
`Cw, bw` (`t18pdc3a_shellDensityL_R`: existential, no control of the ratio) and `β = ξQ + 1 + 2ξ√d > 1`
that no landed lemma provides. -/

/-- **The shared window caps the unit-ceiling exponent**: if the builder's window and the heavy bin's unit
ceiling hold at the same depths `n ε ≤ N ε` for all small `ε`, then `θ₀ ≤ ν·log((1+Cw)/Cw)/log bw`. -/
theorem c7r4_window_cycle {Cw bw r₁ Lcap aH θ₀ ν ε₀ : ℝ} (hCw : 0 < Cw) (hbw : 1 < bw)
    (hr₁ : 0 < r₁) (hLcap : 0 < Lcap) (haH : 0 < aH) (hν : 0 ≤ ν) (hε₀ : 0 < ε₀) (n N : ℝ → ℕ)
    (hnN : ∀ ε ∈ Ioo 0 ε₀, n ε ≤ N ε)
    (hwin : ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      2 * t18MesoRadius R (c7Nν ε ν) + 3 * (ε * R) ≤ r₁ * R / bw ^ N ε)
    (hceil : ∀ ε ∈ Ioo 0 ε₀, (Cw / (1 + Cw)) ^ n ε * Lcap ≤ aH * ε ^ θ₀) :
    θ₀ ≤ ν * (Real.log ((1 + Cw) / Cw) / Real.log bw) := by
  set lam := Real.log ((1 + Cw) / Cw) with hlam
  set lb := Real.log bw with hlb
  have hlb0 : 0 < lb := Real.log_pos hbw
  have hlam0 : 0 < lam := Real.log_pos (by rw [lt_div_iff₀ hCw]; linarith)
  set c₀ := Real.log (512 * r₁) with hc₀
  set A := Real.log aH - Real.log Lcap + lam * c₀ / lb with hA
  by_contra hcon
  rw [not_le] at hcon
  set γ := θ₀ - ν * (lam / lb) with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  -- a small `ε` with `γ·log ε⁻¹ > A`
  set L₀ := |A| / γ + 1 with hL₀
  set ε := min (ε₀ / 2) (min (1 / 2) (Real.exp (-L₀))) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by norm_num) (Real.exp_pos _))
  have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hεexp : ε ≤ Real.exp (-L₀) := (min_le_right _ _).trans (min_le_right _ _)
  have hεI : ε ∈ Ioo 0 ε₀ := ⟨hε0, hεε₀⟩
  set L := -Real.log ε with hLdef
  have hLL₀ : L₀ ≤ L := by
    have := Real.log_le_log hε0 hεexp
    rw [Real.log_exp] at this
    linarith
  have hAL : A < γ * L := by
    have h1 : A ≤ |A| := le_abs_self A
    have h2 : |A| < γ * L₀ := by
      rw [hL₀, mul_add, mul_div_cancel₀ _ hγ0.ne', mul_one]; linarith
    have h3 : γ * L₀ ≤ γ * L := mul_le_mul_of_nonneg_left hLL₀ hγ0.le
    linarith
  -- the builder's window at `R = 1`: `N·log bw < c₀ + ν L`
  have hmeso := (escg_meso_bounds hε0 hε1 hν one_pos).1
  have hW := hwin ε hεI 1 one_pos
  have hεν : 0 < ε ^ ν := Real.rpow_pos_of_pos hε0 ν
  have hbN : 0 < bw ^ N ε := pow_pos (by linarith) _
  have hpowN : bw ^ N ε < 512 * r₁ / ε ^ ν := by
    have h1 : 2 * (ε ^ ν * 1 / 1024) < r₁ * 1 / bw ^ N ε := by nlinarith
    rw [lt_div_iff₀ hεν]
    rw [lt_div_iff₀ hbN] at h1
    nlinarith
  have hNlog : (N ε : ℝ) * lb < c₀ + ν * L := by
    have h1 := Real.log_lt_log hbN hpowN
    rw [Real.log_pow, Real.log_div (by positivity) hεν.ne', Real.log_rpow hε0] at h1
    rw [hc₀, hLdef]; linarith
  -- the ceiling in logarithms: `-lam·n + log Lcap ≤ log aH - θ₀ L`
  have hC := hceil ε hεI
  have hfac : 0 < (Cw / (1 + Cw)) ^ n ε := pow_pos (div_pos hCw (by linarith)) _
  have hlogC : -(lam * n ε) + Real.log Lcap ≤ Real.log aH - θ₀ * L := by
    have h1 := Real.log_le_log (mul_pos hfac hLcap) hC
    rw [Real.log_mul hfac.ne' hLcap.ne', Real.log_mul haH.ne' (Real.rpow_pos_of_pos hε0 _).ne',
      Real.log_pow, Real.log_rpow hε0] at h1
    have hinv : Real.log (Cw / (1 + Cw)) = -lam := by
      rw [hlam, ← Real.log_inv, inv_div]
    rw [hinv] at h1
    rw [hLdef]; linarith
  -- `n ≤ N` and the window: `lam·n ≤ lam·(c₀ + ν L)/lb`
  have hnle : lam * (n ε : ℝ) ≤ lam * ((c₀ + ν * L) / lb) := by
    refine mul_le_mul_of_nonneg_left ?_ hlam0.le
    rw [le_div_iff₀ hlb0]
    have : (n ε : ℝ) ≤ N ε := by exact_mod_cast hnN ε hεI
    nlinarith
  have hkey : γ * L ≤ A := by
    have e : lam * ((c₀ + ν * L) / lb) = lam * c₀ / lb + ν * (lam / lb) * L := by
      field_simp
    rw [hγ, hA]
    nlinarith
  linarith

/-- **With EscG's landed `ν₀`** (`ν < θ₀/(4β)`), the shared window forces
`4β·log bw < log((1+Cw)/Cw)`: revision 4's order (θ₀, then ν < ν₀(θ₀)) is consistent only for shell
constants with this ratio, which no landed lemma gives. -/
theorem c7r4_window_cycle_escG {Cw bw r₁ Lcap aH θ₀ ν ε₀ β : ℝ} (hCw : 0 < Cw) (hbw : 1 < bw)
    (hr₁ : 0 < r₁) (hLcap : 0 < Lcap) (haH : 0 < aH) (hν : 0 ≤ ν) (hε₀ : 0 < ε₀) (n N : ℝ → ℕ)
    (hnN : ∀ ε ∈ Ioo 0 ε₀, n ε ≤ N ε)
    (hwin : ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      2 * t18MesoRadius R (c7Nν ε ν) + 3 * (ε * R) ≤ r₁ * R / bw ^ N ε)
    (hceil : ∀ ε ∈ Ioo 0 ε₀, (Cw / (1 + Cw)) ^ n ε * Lcap ≤ aH * ε ^ θ₀)
    (hβ : 0 < β) (hνβ : ν < θ₀ / (4 * β)) :
    4 * β * Real.log bw < Real.log ((1 + Cw) / Cw) := by
  have h := c7r4_window_cycle hCw hbw hr₁ hLcap haH hν hε₀ n N hnN hwin hceil
  have hlb0 : 0 < Real.log bw := Real.log_pos hbw
  have hlam0 : 0 < Real.log ((1 + Cw) / Cw) := Real.log_pos (by rw [lt_div_iff₀ hCw]; linarith)
  have h4β : 0 < 4 * β := by positivity
  have hνlt : ν * (4 * β) < θ₀ := by rwa [lt_div_iff₀ h4β] at hνβ
  by_contra hcon
  rw [not_lt] at hcon
  -- `θ₀ ≤ ν·lam/lb ≤ ν·4β < θ₀`
  have h2 : Real.log ((1 + Cw) / Cw) / Real.log bw ≤ 4 * β := by
    rw [div_le_iff₀ hlb0]; linarith
  have h3 : ν * (Real.log ((1 + Cw) / Cw) / Real.log bw) ≤ ν * (4 * β) :=
    mul_le_mul_of_nonneg_left h2 hν
  linarith

/-! ## §10. F1's repair, deterministic half: two windows

The repair takes the unit ceiling from a DEEP D3a window `(N₂, n₂)` (down to the label scale, as in C4),
and the builder's label conjunct from the MESO window `(N₁, n₁)` (for `Hsep`). D3a's window is a
deterministic consequence of the shell count at the label's site (`t18pdc3a_visitSpan_le`), so a label
at one depth is a label at any depth whose shell count holds at its site (`c7r4_labelAt_rewindow`). The
heavy bin then runs on the deep labels and its output carries the meso labels
(`c7r4_heavyBin_twoWindow`). -/

/-- **A D3a label at one depth is a label at any depth whose shell count holds at its site** (all
conjuncts but the window are depth-free; the window is `t18pdc3a_visitSpan_le` at the new depth, the
endpoints being `R/16`-far from the site). -/
theorem c7r4_labelAt_rewindow {d : ℕ} {A : ExtMetric (Space d)} {s : ℝ → Space d → ℝ}
    {Work : Space d → ℤ → Prop} {gOf : ℤ → Space d → Space d} {G : Set ℤ}
    {aH AH ε R C b r₀ L u v t : ℝ} {N n N' n' : ℕ} {j : ℤ} {g : Space d}
    (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀) (hbr₀ : b * r₀ ≤ R / 16)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L))
    (hshell : n' ≤ ((Finset.range N').filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ g k).card)
    (hlab : T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N n (fun τ => (Q τ : Space d)) L u v
      t j g) :
    T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N' n' (fun τ => (Q τ : Space d)) L u v t j g := by
  obtain ⟨h1, h2, h3, h4, h0, hL, hg1, hg2, -⟩ := hlab
  refine ⟨h1, h2, h3, h4, h0, hL, hg1, hg2, ?_⟩
  have hbpos : 0 < b := by linarith
  have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont g N' n' hshell (by linarith)
    (by linarith)
  obtain ⟨t₁, t₂, h12, hlen12, hwin⟩ := t18pdc3a_window_of_visitSpan hsp
  refine ⟨t₁, t₂, h12, hlen12, fun τ hτ hτg => hwin τ hτ ?_⟩
  exact (t18pdc3a_mem_cbox_iff (div_nonneg hr₀.le (pow_pos hbpos _).le)).2 hτg

/-- **The two-window heavy bin** (F1's repair at one realization): D3a's labels at the deep depth
`(N₂, n₂)` feed `t18pdc3c_separatedHeavyBin_of_d3a` (unit ceiling `hwin` and `hsmallN` at the deep
`n₂`, window radius `hwinr` at `N₂`); the meso shell count at every site of the band gives every
selected label at the meso depth `(N₁, n₁)` too (`c7r4_labelAt_rewindow`), and conjunct 4 is re-derived
at the meso `n₁` (`t18pdc3c_hN`, from `hsmallN₁`). The output is the builder premise's conjuncts 1–6
at the meso depth, the labels at both depths, one level and profile, the colour separation and the
unit range. -/
theorem c7r4_heavyBin_twoWindow {d : ℕ} {Lab : Type*} [DecidableEq Lab]
    (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    (gOf : ℤ → Space d → Space d) (G : Set ℤ) {aH AH ε R Cw bw r₀ L u v : ℝ} {N₁ n₁ N₂ n₂ : ℕ}
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L))
    (hbw : 1 < bw) (hr₀ : 0 < r₀) (hbr₀ : bw * r₀ ≤ R / 16)
    (hshell₁ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) Cw bw r₀ w k).card)
    (lab : ℤ × Space d → Lab) (hlab : Function.Injective lab) (M : ℕ)
    [NeZero M] (J : ℕ) {B₀ θ₀ : ℝ} (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε)
    (hεe : ε < Real.exp (-1)) (hε32 : 32 * ε ≤ 1) (hR : 0 < R)
    {S ℓ₀ v₀ Lcap : ℝ} (hu0 : 0 ≤ u) (huv' : u < v) (hvL : v ≤ L)
    (hlabels : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space d,
      T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N₂ n₂ (fun τ => (Q τ : Space d)) L u v t
        j g)
    (idx : ℤ × Space d → Fin d → ℤ) (mesh : ℤ → ℝ) (prof : ℤ × Space d → Fin J)
    (grid : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ → Finset Lab)
    (hsite : ∀ t j g, T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N₂ n₂
      (fun τ => (Q τ : Space d)) L u v t j g → g = gridPoint (mesh (j + 1)) (idx (j, g)))
    (hgrid : ∀ t j g, T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N₂ n₂
      (fun τ => (Q τ : Space d)) L u v t j g →
      lab (j, g) ∈ grid (t18pdc3cKey ε R S (j + 1) (t18pdc3cColor M (idx (j, g))) (prof (j, g))
        (s ((64 : ℝ) ^ (j + 1)) g)))
    (hlo : ∀ t j g, T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N₂ n₂
      (fun τ => (Q τ : Space d)) L u v t j g → ε ^ B₀ * S ≤ s ((64 : ℝ) ^ (j + 1)) g)
    (hlen : ∀ a ∈ Icc 0 L, ∀ c ∈ Icc 0 L, a ≤ c →
      A ((Q a : Space d), (Q c : Space d)) ≤ ENNReal.ofReal (c - a))
    (haH : 0 < aH) (hCw : 0 ≤ Cw) (hLcap : L ≤ Lcap * S)
    (hwinr : 2 * (ε * R) ≤ r₀ / bw ^ N₂) (hwin : (Cw / (1 + Cw)) ^ n₂ * Lcap ≤ aH * ε ^ θ₀)
    (hAH : 0 < AH) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (huv : ℓ₀ * S ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * AH * t18pdc3cCB (Fintype.card (Fin d → ZMod M)) J B₀))
    {wm : ℝ} (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    {k : ℕ} {a Ccmp Lc : ℝ} (ha : 0 < a) (hLc : ℓ₀ * S ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * ((Cw / (1 + Cw)) ^ n₂ * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN₁ : (2 * ((Cw / (1 + Cw)) ^ n₁ * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ Ccmp * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀) :
    ∃ b ∈ assemblyBins (Fintype.card (Fin d → ZMod M)) J B₀ θ₀ ε, ∃ S0 : Finset Lab,
      S0 ⊆ grid b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
      2 * k ≤ S0.card ∧
      2 * ⌊(Cw / (1 + Cw)) ^ n₁ * L / (a * assemblyQ b * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card ∧
      ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
      a / 2 * k * assemblyQ b * S ≤ Lc ∧
      ∃ Λ : Finset (ℤ × Space d), S0 = Λ.map ⟨lab, hlab⟩ ∧
        (∀ jg ∈ Λ, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
          T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N₁ n₁ (fun τ => (Q τ : Space d)) L u
            v t jg.1 jg.2 ∧
          T18PDc3aLabelAt A s Work gOf G aH AH ε R Cw bw r₀ N₂ n₂ (fun τ => (Q τ : Space d)) L u
            v t jg.1 jg.2) ∧
        (∀ jg ∈ Λ, ∀ jg' ∈ Λ, jg.1 = jg'.1 ∧ prof jg = prof jg') ∧
        (∀ jg ∈ Λ, ∀ jg' ∈ Λ, jg ≠ jg' → wm * ((64 : ℝ) ^ (jg.1 + 1) + (64 : ℝ) ^ (jg'.1 + 1)) <
          cubicalRadius (jg.2 - jg'.2)) ∧
        (∀ jg ∈ Λ, assemblyQ b * S ≤ s ((64 : ℝ) ^ (jg.1 + 1)) jg.2 ∧
          s ((64 : ℝ) ^ (jg.1 + 1)) jg.2 ≤ 2 * assemblyQ b * S) := by
  have hP : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L) := hcont
  obtain ⟨b, hb, S0, hS0, hcount, hNk, -, herr, hθL, Λ, hΛS, hsame, hsepΛ, hunitΛ, -⟩ :=
    t18pdc3c_separatedHeavyBin_of_d3a A s Work gOf G (fun τ => (Q τ : Space d)) lab hlab M J hB₀
      hθ₀ hε hεe hε32 hR hu0 huv' hvL hP hlabels idx mesh prof grid hsite hgrid hlo hlen haH hCw
      hLcap hwinr hwin hAH hS hℓ₀ huv hv₀ hmesh hsep ha hLc hsmallk hsmallN hsmallE hsmallθ
  -- conjunct 4 at the meso depth
  have hq := assemblyQ_pos b
  have hqe := t18pdc3c_assemblyQ_le hb
  have hL2 : 0 < (Real.log ε⁻¹) ^ 2 := by
    have hε1 : ε < 1 := by linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
    have : 1 < ε⁻¹ := one_lt_inv₀ hε |>.mpr hε1
    exact pow_pos (Real.log_pos this) 2
  have hfac : 0 ≤ (Cw / (1 + Cw)) ^ n₁ := pow_nonneg (div_nonneg hCw (by linarith)) n₁
  have hL0 : 0 ≤ L := hgeo.1.1
  have hN₁ := t18pdc3c_hN (k := k) (N := S0.card) hq ha hS hL2 (mul_nonneg hfac hL0) hqe hcount
    (by
      calc (Cw / (1 + Cw)) ^ n₁ * L ≤ (Cw / (1 + Cw)) ^ n₁ * (Lcap * S) :=
            mul_le_mul_of_nonneg_left hLcap hfac
        _ = (Cw / (1 + Cw)) ^ n₁ * Lcap * S := by ring) hsmallN₁
  refine ⟨b, hb, S0, hS0, hcount, hNk, hN₁, herr, hθL, Λ.map (Function.Embedding.subtype _), ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hΛS, Finset.map_map]; rfl
  · intro jg hjg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hjg
    obtain ⟨t, ht, hG⟩ := i.2
    refine ⟨t, ht, ?_, hG⟩
    have hgband : R ≤ cubicalRadius i.1.2 ∧ cubicalRadius i.1.2 ≤ 2 * R := ⟨hG.2.2.2.2.2.2.1,
      hG.2.2.2.2.2.2.2.1⟩
    exact c7r4_labelAt_rewindow hCw hbw hr₀ hbr₀ Q hgeo hunit hcont
      (hshell₁ _ hgband.1 hgband.2) hG
  · intro jg hjg jg' hjg'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hjg
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hjg'
    exact hsame i hi i' hi'
  · intro jg hjg jg' hjg' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hjg
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hjg'
    exact hsepΛ i hi i' hi' (fun h => hne (by rw [h]))
  · intro jg hjg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hjg
    exact hunitΛ i hi

/-! ## §11. F1's repair, constants half: θ₀ from the deep window, before ν -/

/-- **The deep window depth** (C4's `N₂(ε)`): the largest `N` with `2ε ≤ r₁/b^N`. -/
def c7r4DeepN (b r₁ ε : ℝ) : ℕ := ⌊Real.logb b (r₁ / (2 * ε))⌋₊

/-- The deep depth reaches the label scale: `2ε ≤ r₁/b^{N₂(ε)}` (D3c's `hwinr` at `r₀ = r₁R`). -/
theorem c7r4_deepN_window {b r₁ ε : ℝ} (hb : 1 < b) (hr₁ : 0 < r₁) (hε : 0 < ε)
    (hε1 : 2 * ε ≤ r₁) : 2 * ε ≤ r₁ / b ^ c7r4DeepN b r₁ ε := by
  have h2ε : 0 < 2 * ε := by positivity
  have hx : 0 ≤ Real.logb b (r₁ / (2 * ε)) :=
    Real.logb_nonneg hb (by rw [le_div_iff₀ h2ε]; linarith)
  have hN := Nat.floor_le hx
  have hpow : b ^ c7r4DeepN b r₁ ε ≤ r₁ / (2 * ε) := by
    rw [← Real.rpow_natCast]
    calc b ^ ((c7r4DeepN b r₁ ε : ℕ) : ℝ) ≤ b ^ (Real.logb b (r₁ / (2 * ε))) :=
          Real.rpow_le_rpow_of_exponent_le hb.le hN
      _ = r₁ / (2 * ε) := Real.rpow_logb (by linarith) hb.ne' (by positivity)
  have hbpos : 0 < b ^ c7r4DeepN b r₁ ε := pow_pos (by linarith) _
  rw [le_div_iff₀ hbpos]
  rw [le_div_iff₀ h2ε] at hpow
  calc 2 * ε * b ^ c7r4DeepN b r₁ ε = b ^ c7r4DeepN b r₁ ε * (2 * ε) := by ring
    _ ≤ r₁ := hpow

/-- **The unit ceiling at the deep window, with θ₀ independent of ν** (F1's repair): for O10's shell
constants `C, b, r₁` and density `θs` (good shells `⌈θs·N⌉ − k₀` among the first `N`), the exponent
`θ₀ := θs·log((1+C)/C)/(2 log b) > 0` satisfies D3c's ceiling `(C/(1+C))^{n₂}·Lcap ≤ aH·ε^{θ₀}` at the
deep depth `N₂(ε) = c7r4DeepN b r₁ ε`, `n₂ = ⌈θs N₂⌉ − k₀`, for all small `ε`, together with the window
radius `2ε ≤ r₁/b^{N₂}`. Nothing here depends on `ν`, so EscG's `ν < ν₀(θ₀)` comes after. -/
theorem c7r4_deep_ceiling {C b r₁ θs Lcap aH : ℝ} (k₀ : ℕ) (hC : 0 < C) (hb : 1 < b)
    (hr₁ : 0 < r₁) (hθs : 0 < θs) (hLcap : 0 < Lcap) (haH : 0 < aH) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      2 * ε ≤ r₁ / b ^ c7r4DeepN b r₁ ε ∧
      (C / (1 + C)) ^ (⌈θs * c7r4DeepN b r₁ ε⌉₊ - k₀) * Lcap ≤ aH * ε ^ θ₀ := by
  set lam := Real.log ((1 + C) / C) with hlam
  set lb := Real.log b with hlb
  have hlb0 : 0 < lb := Real.log_pos hb
  have hlam0 : 0 < lam := Real.log_pos (by rw [lt_div_iff₀ hC]; linarith)
  set θ₀ := lam * θs / (2 * lb) with hθ₀def
  have hθ₀ : 0 < θ₀ := by positivity
  have h2θ : 2 * θ₀ * lb = lam * θs := by rw [hθ₀def]; field_simp
  set A' := lam * (θs + k₀) + Real.log Lcap - Real.log aH - 2 * θ₀ * Real.log (r₁ / 2) with hA'
  refine ⟨θ₀, hθ₀, min (r₁ / 4) (Real.exp (-(|A'| / θ₀ + 1))),
    lt_min (by positivity) (Real.exp_pos _), fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hεr : ε < r₁ / 4 := hε.2.trans_le (min_le_left _ _)
  have hεexp : ε < Real.exp (-(|A'| / θ₀ + 1)) := hε.2.trans_le (min_le_right _ _)
  refine ⟨c7r4_deepN_window hb hr₁ hε0 (by linarith), ?_⟩
  set N := c7r4DeepN b r₁ ε with hNdef
  set x := Real.logb b (r₁ / (2 * ε)) with hxdef
  set L := -Real.log ε with hLdef
  have h2ε : 0 < 2 * ε := by positivity
  have hx0 : 0 ≤ x := Real.logb_nonneg hb (by rw [le_div_iff₀ h2ε]; linarith)
  have hNx : x - 1 < (N : ℝ) := by have := Nat.lt_floor_add_one x; rw [hNdef]; unfold c7r4DeepN; linarith
  have hxlb : x * lb = Real.log (r₁ / 2) + L := by
    rw [hxdef, Real.logb, div_mul_cancel₀ _ hlb0.ne', Real.log_div hr₁.ne' h2ε.ne',
      Real.log_div hr₁.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_mul (by norm_num) hε0.ne', hLdef]
    ring
  -- the number of good shells, as a real
  set n := ⌈θs * N⌉₊ - k₀ with hndef
  have hn : θs * (x - 1) - k₀ ≤ (n : ℝ) := by
    have hc : θs * (N : ℝ) ≤ (⌈θs * N⌉₊ : ℝ) := Nat.le_ceil _
    have hsub : ((⌈θs * N⌉₊ : ℕ) : ℝ) - k₀ ≤ (n : ℝ) := by
      rw [hndef]
      rcases le_total k₀ ⌈θs * N⌉₊ with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : ((⌈θs * N⌉₊ : ℕ) : ℝ) ≤ k₀ := by exact_mod_cast h
        linarith
    have : θs * (x - 1) ≤ θs * N := mul_le_mul_of_nonneg_left hNx.le hθs.le
    linarith
  -- `L` is large
  have hLbig : |A'| / θ₀ + 1 < L := by
    have := Real.log_lt_log hε0 hεexp
    rw [Real.log_exp] at this
    rw [hLdef]; linarith
  have hθL : A' < θ₀ * L := by
    have h1 : A' ≤ |A'| := le_abs_self A'
    have h2 : |A'| < θ₀ * L := by
      have := mul_lt_mul_of_pos_left hLbig hθ₀
      rw [mul_add, mul_div_cancel₀ _ hθ₀.ne', mul_one] at this
      linarith
    linarith
  -- logarithms
  have hfac : 0 < (C / (1 + C)) ^ n := pow_pos (div_pos hC (by linarith)) _
  have hlhs : 0 < (C / (1 + C)) ^ n * Lcap := mul_pos hfac hLcap
  have hrhs : 0 < aH * ε ^ θ₀ := mul_pos haH (Real.rpow_pos_of_pos hε0 _)
  rw [← Real.log_le_log_iff hlhs hrhs, Real.log_mul hfac.ne' hLcap.ne',
    Real.log_mul haH.ne' (Real.rpow_pos_of_pos hε0 _).ne', Real.log_pow, Real.log_rpow hε0]
  have hinv : Real.log (C / (1 + C)) = -lam := by rw [hlam, ← Real.log_inv, inv_div]
  rw [hinv]
  have hlogε : Real.log ε = -L := by rw [hLdef]; ring
  rw [hlogε]
  -- `-lam·n ≤ -lam·(θs(x-1) - k₀) = -2θ₀(log(r₁/2) + L) + lam(θs + k₀)`
  have hstep : -(lam * (n : ℝ)) ≤ -(2 * θ₀ * (Real.log (r₁ / 2) + L)) + lam * (θs + k₀) := by
    have h1 : lam * (θs * (x - 1) - k₀) ≤ lam * n := mul_le_mul_of_nonneg_left hn hlam0.le
    have h2 : lam * θs * x = 2 * θ₀ * (Real.log (r₁ / 2) + L) := by
      rw [← hxlb, ← h2θ]; ring
    nlinarith
  have : (n : ℝ) * -lam = -(lam * n) := by ring
  rw [this]
  rw [hA'] at hθL
  nlinarith

/-! ## §12. P1: the C7 builder premise at one realization, from D3a's labels

The heavy bin is generic in the working predicate, so the label's O9-PC environment (for (C)) and the
deep visit (for (V)) ride along it inside a strengthened, path-dependent predicate `c7r4WorkV`
(`c7r2_labelAt_withEnv`'s device, with the visit added). -/

/-- The strengthened working predicate of P1: the record's `Work`, the environment `Env` at the site one
level up, and a visit of the path `P` on `[0, L]` within `64^j/2` of the site. -/
def c7r4WorkV {d : ℕ} (Work : Space d → ℤ → Prop) (Env : Space d → ℤ → Prop) (P : ℝ → Space d)
    (L : ℝ) : Space d → ℤ → Prop :=
  fun z j => Work z j ∧ Env z (j + 1) ∧ ∃ τ ∈ Icc 0 L, cubicalRadius (P τ - z) < (64 : ℝ) ^ j / 2

/-- D3a's label is monotone in the working predicate. -/
theorem c7r4_labelAt_mono {d : ℕ} {A : ExtMetric (Space d)} {s : ℝ → Space d → ℝ}
    {Work Work' : Space d → ℤ → Prop} (hW : ∀ z j, Work' z j → Work z j)
    {gOf : ℤ → Space d → Space d} {G : Set ℤ} {aH AH ε R C b r₀ : ℝ} {N n : ℕ} {P : ℝ → Space d}
    {L u v t : ℝ} {j : ℤ} {g : Space d}
    (H : T18PDc3aLabelAt A s Work' gOf G aH AH ε R C b r₀ N n P L u v t j g) :
    T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N n P L u v t j g := by
  obtain ⟨⟨hj, hj1, z, hw, hz⟩, rest⟩ := H
  exact ⟨⟨hj, hj1, z, hW z j hw, hz⟩, rest⟩

/-- `o16c7_labelGeometryEnvV`'s output (at `gOf = id`, at a time of `[0, L]`) is a label of the
strengthened predicate. -/
theorem c7r4_labelAt_workV {d : ℕ} {A : ExtMetric (Space d)} {s : ℝ → Space d → ℝ}
    {Work : Space d → ℤ → Prop} {Env : Space d → ℤ → Prop} {G : Set ℤ}
    {aH AH ε R C b r₀ : ℝ} {N n : ℕ} {P : ℝ → Space d} {L u v t : ℝ} {j : ℤ} {g : Space d}
    (ht : t ∈ Icc 0 L)
    (H : T18PDc3aLabelAt A s Work (fun _ z => z) G aH AH ε R C b r₀ N n P L u v t j g ∧
      Env g (j + 1) ∧ ∃ z : Space d, cubicalRadius (P t - z) < (64 : ℝ) ^ j / 2 ∧ z = g) :
    T18PDc3aLabelAt A s (c7r4WorkV Work Env P L) (fun _ z => z) G aH AH ε R C b r₀ N n P L u v
      t j g := by
  obtain ⟨⟨⟨hj, hj1, z, hw, hz⟩, rest⟩, henv, z', hz', hz'g⟩ := H
  have hzg : z = g := hz
  subst hzg
  subst hz'g
  exact ⟨⟨hj, hj1, z', ⟨hw, henv, t, ht, hz'⟩, rfl⟩, rest⟩

/-- **P1's premise producer** (one realization): from D3a's labels with O9-PC's environment and the
visit (`o16c7_labelGeometryEnvV`'s output at the **deep** depth `(N₂, n₂)`), the meso shell count, and
C4's grid/site/lower-unit data, the two-window heavy bin (`c7r4_heavyBin_twoWindow`) selects a bin `b` and
labels `S0` satisfying the C7 builder premise `T18CoreBuilderPremC7pc` at the **meso** depth
`(Nm, nm)` — all twelve conjuncts, (C) in site form (`c7r3_site_of_labelEnv`), (E) and (O)
(`c7r4_premEO`, off `c7EscGEventB`) — and the deep visit (V) (`o16c7_deepVisit_of_labels`). The record's
`Work` need only imply the combined predicate `t18WorkC7o`. -/
theorem c7r4_premC7pc_of_labels (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    (R : ℝ) (k : ℕ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (Cga : ℝ) (M₀ : ℕ) (εc AHc AHo ν mE θ₀ : ℝ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) {AH ε Cw bw r₀ L u v : ℝ} {Nm nm N₂ n₂ : ℕ}
    (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L)
    (hunitQ : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (M : ℕ) [NeZero M] (J : ℕ)
    (grid : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (profL : T18C4Lab p.d → Fin J) (idx : ℤ × Space p.d → Fin p.d → ℤ) (mesh : ℤ → ℝ)
    {B₀ ℓ₀ v₀ Lcap wm a Ccmp Lc : ℝ}
    (hWorkC7o : ∀ z j, Work z j → t18WorkC7o p D E c aH aO K Θ Cga M₀ ω z j)
    (hWorkSite : ∀ z j, Work z j → z = gridPoint (mesh (j + 1)) (idx (j, z)))
    (hu0 : 0 ≤ u) (huv' : u < v) (hvL : v ≤ L)
    (hbandUV : ∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (Q τ : Space p.d) ∧
      cubicalRadius (Q τ : Space p.d) ≤ 13 * R / 8)
    (hlabels : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space p.d,
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N₂ n₂ (fun τ => (Q τ : Space p.d)) L u v t j g ∧
      o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω g (j + 1) ∧
      ∃ z : Space p.d, cubicalRadius ((Q t : Space p.d) - z) < (64 : ℝ) ^ j / 2 ∧ z = g)
    (hlen : ∀ a ∈ Icc 0 L, ∀ c ∈ Icc 0 L, a ≤ c →
      (D ω).toExtMetric ((Q a : Space p.d), (Q c : Space p.d)) ≤ ENNReal.ofReal (c - a))
    (hLo : ω ∉ t18pdc3cLoEvent p c B₀ ε R)
    (hgrid : ∀ t j g kk, T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work
        (fun _ z => z) G aH AH ε R Cw bw r₀ N₂ n₂ (fun τ => (Q τ : Space p.d)) L u v t j g →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ grid (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, g))) (profL (g, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)))
    (hbw : 1 < bw) (hr₀ : 0 < r₀) (hbr₀ : bw * r₀ ≤ R / 16)
    (hshellm : ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      nm ≤ ((Finset.range Nm).filter fun k =>
        t18pdc3aShellGood (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Cw bw r₀ w k).card)
    (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hε32 : 32 * ε ≤ 1)
    (hR : 0 < R) (haH : 0 < aH) (hCw : 0 ≤ Cw) (hLcap : L ≤ Lcap * i11RawUnit p c R 0 ω)
    (hwinr : 2 * (ε * R) ≤ r₀ / bw ^ N₂) (hwin : (Cw / (1 + Cw)) ^ n₂ * Lcap ≤ aH * ε ^ θ₀)
    (hAH : 0 < AH) (hS : 0 < i11RawUnit p c R 0 ω) (hℓ₀ : 0 < ℓ₀)
    (huv : ℓ₀ * i11RawUnit p c R 0 ω ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * AH * t18pdc3cCB (Fintype.card (Fin p.d → ZMod M)) J B₀))
    (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    (ha : 0 < a) (hLc : ℓ₀ * i11RawUnit p c R 0 ω ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * ((Cw / (1 + Cw)) ^ n₂ * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallNm : (2 * ((Cw / (1 + Cw)) ^ nm * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ Ccmp * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀)
    -- (E), (O), and the level gap below the mesoscopic top
    (hω : ω ∉ c7EscGEventB p D c ν θ₀ (2 * mE) ε R) (hmE : 0 ≤ mE)
    (hν0 : 0 ≤ ν) (hgap : 3 ≤ (1 - ν) * Real.logb 64 ε⁻¹)
    (hCga : 0 ≤ Cga) (hAHo : 0 ≤ AHo) (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm)
    (hβ : K.βm ≤ t18o17β Cga) :
    ∃ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε, ∃ S0 : Finset (T18C4Lab p.d),
      T18CoreBuilderPremC7pc p D E ω R k c Θ aH aO K εc AHc AHo ν mE Work G AH ε Cw bw r₀ Nm nm
        (fun τ => (Q τ : Space p.d)) L u v b S0 (grid b) profL B₀ v₀ wm a Ccmp Lc ∧
      T18O13DeepVisit p (fun τ => (Q τ : Space p.d)) L S0 := by
  set A := (D ω).toExtMetric with hA
  set s : ℝ → Space p.d → ℝ := fun r z => i11RawUnit p c r z ω with hs
  set W' := c7r4WorkV Work (fun g J => o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω g J)
    (fun τ => (Q τ : Space p.d)) L with hW'
  set lab := t18c4lab D E Θ ω with hlabdef
  have hlab : Function.Injective lab := t18c4lab_injective D E Θ ω
  have hW'W : ∀ z j, W' z j → Work z j := fun z j h => h.1
  have hcertW : ∀ z j, Work z j →
      ∃ kk : ℕ, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (z, j, kk) := by
    intro z j hw
    obtain ⟨kk, hk, -⟩ := (hWorkC7o z j hw).1.1
    exact ⟨kk, hk⟩
  have hWorkOf : ∀ {N n : ℕ} {t : ℝ} {j : ℤ} {g : Space p.d},
      T18PDc3aLabelAt A s W' (fun _ z => z) G aH AH ε R Cw bw r₀ N n
        (fun τ => (Q τ : Space p.d)) L u v t j g → W' g j := by
    intro N n t j g hG
    obtain ⟨z, hz, hzg⟩ := hG.1.2.2
    exact hzg ▸ hz
  have hspecOf : ∀ t j g, T18PDc3aLabelAt A s W' (fun _ z => z) G aH AH ε R Cw bw r₀ N₂ n₂
      (fun τ => (Q τ : Space p.d)) L u v t j g →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (lab (j, g)) ∧
        ∀ k' < t18c4K D E Θ ω j g, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k') :=
    fun t j g hG => t18c4K_spec D E Θ ω (hcertW g j (hWorkOf hG).1)
  have hε1 : ε ≤ 1 := by linarith
  have hlo := t18pdc3c_hlo_of_not_event p c hε1 hR hLo A W' (fun _ z => z) G aH AH Cw bw r₀ L u v
    N₂ n₂ (fun τ => (Q τ : Space p.d))
  have hlabelsW : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space p.d,
      T18PDc3aLabelAt A s W' (fun _ z => z) G aH AH ε R Cw bw r₀ N₂ n₂
        (fun τ => (Q τ : Space p.d)) L u v t j g := by
    intro t ht
    obtain ⟨j, g, H⟩ := hlabels t ht
    have htL : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨j, g, c7r4_labelAt_workV htL H⟩
  obtain ⟨b, hb, S0, hS0, hcount, hNk, hN, herr, hθL, Λ, hΛS, hlabΛ, hsame, hsepΛ, hunit⟩ :=
    c7r4_heavyBin_twoWindow (Lab := T18C4Lab p.d) A s W' (fun _ z => z) G Q hgeo hunitQ hcont
      hbw hr₀ hbr₀ hshellm lab hlab M J hB₀ hθ₀ hε hεe hε32 hR hu0 huv' hvL hlabelsW idx mesh
      (fun jg => profL (lab jg)) grid
      (fun t j g hG => hWorkSite g j (hWorkOf hG).1)
      (fun t j g hG => hgrid t j g _ (c7r4_labelAt_mono hW'W hG) (hspecOf t j g hG).1
        (hspecOf t j g hG).2)
      hlo hlen haH hCw hLcap hwinr hwin hAH hS hℓ₀ huv hv₀ hmesh hsep (k := k) (Ccmp := Ccmp) ha
      hLc hsmallk hsmallN hsmallNm hsmallE hsmallθ
  -- the labels of `S0` are the images of `Λ`
  have hmem : ∀ i ∈ S0, ∃ jg ∈ Λ, lab jg = i := by
    intro i hi
    rw [hΛS] at hi
    obtain ⟨jg, hjg, he⟩ := Finset.mem_map.mp hi
    exact ⟨jg, hjg, he⟩
  have hlabS : ∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt A s W' (fun _ z => z) G aH AH ε R Cw bw r₀ Nm nm
        (fun τ => (Q τ : Space p.d)) L u v t i.2.1 i.1 := by
    intro i hi
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨t, ht, hG, -⟩ := hlabΛ jg hjg
    exact ⟨t, ht, hG⟩
  have hW'S : ∀ i ∈ S0, W' i.1 i.2.1 := by
    intro i hi
    obtain ⟨t, -, hG⟩ := hlabS i hi
    exact hWorkOf hG
  have hcertS : ∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i := by
    intro i hi
    have hw := (hW'S i hi).1
    obtain ⟨jg, -, rfl⟩ := hmem i hi
    exact (t18c4K_spec D E Θ ω (hcertW jg.2 jg.1 hw)).1
  have hWoS : ∀ i ∈ S0, t18WorkC7o p D E c aH aO K Θ Cga M₀ ω i.1 i.2.1 := fun i hi =>
    hWorkC7o _ _ (hW'S i hi).1
  have hWS : ∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1 := fun i hi => (hWoS i hi).1
  have hsameS : ∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i' := by
    intro i hi i' hi'
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨jg', hjg', rfl⟩ := hmem i' hi'
    exact hsame jg hjg jg' hjg'
  have hsepS : ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1) := by
    intro i hi i' hi' hne
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨jg', hjg', rfl⟩ := hmem i' hi'
    exact hsepΛ jg hjg jg' hjg' (fun h => hne (h ▸ rfl))
  have hunitS : ∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω := by
    intro i hi
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    exact hunit jg hjg
  -- the geometry of a selected label: band, scale
  have hgeoS : ∀ i ∈ S0, 9 * R / 8 ≤ cubicalRadius i.1 ∧ cubicalRadius i.1 ≤ 15 * R / 8 ∧
      cubicalRadius i.1 ≤ 2 * R ∧ (64 : ℝ) ^ (i.2.1 + 1) ≤ ε * R := by
    intro i hi
    obtain ⟨t, ht, hG⟩ := hlabS i hi
    obtain ⟨⟨-, hj1, -⟩, hvis, -, -, -, -, -, hg2, -⟩ := hG
    have hr : (64 : ℝ) ^ (i.2.1 + 1) ≤ ε * R := hj1.2
    have hvis' : cubicalRadius ((Q t : Space p.d) - i.1) < (64 : ℝ) ^ (i.2.1 + 1) / 2 := hvis
    have htuv : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hb1, hb2⟩ := hbandUV t htuv
    have h1 := cubicalRadius_sub_le (Q t : Space p.d) i.1 0
    have h2 := cubicalRadius_sub_le i.1 (Q t : Space p.d) 0
    rw [sub_zero, sub_zero] at h1 h2
    rw [cubicalRadius_sub_comm] at h2
    have hεR : ε * R ≤ R / 32 := by nlinarith
    exact ⟨by linarith, by linarith, hg2, hr⟩
  -- the level gap below the mesoscopic top
  have hlev : ∀ i ∈ S0, i.2.1 + 1 + 2 ≤ t18MesoLevel R (c7Nν ε ν) := by
    intro i hi
    have hε1' : ε < 1 := by linarith
    have := escC7_level_gap hε hε1' hν0 hR (hgeoS i hi).2.2.2
    have h1 : (1 : ℝ) < (((t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 1) : ℤ)) : ℝ) := by linarith
    have h2 : (1 : ℤ) < t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 1) := by exact_mod_cast h1
    omega
  have hradS : ∀ i ∈ S0, 8 * t18c4radR i ≤ t18MesoRadius R (c7Nν ε ν) := by
    intro i hi
    have hpow : (64 : ℝ) ^ (i.2.1 + 1 + 2) ≤ (64 : ℝ) ^ t18MesoLevel R (c7Nν ε ν) :=
      zpow_le_zpow_right₀ (by norm_num) (hlev i hi)
    rw [zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)] at hpow
    have hj : (0 : ℝ) < (64 : ℝ) ^ (i.2.1 + 1) := zpow_pos (by norm_num) _
    unfold t18c4radR t18MesoRadius
    norm_num at hpow
    linarith
  -- (C), site form
  have hCS : ∀ i ∈ S0, i.2.1 + 2 < t18MesoLevel R (c7Nν ε ν) ∧
      ∃ x' : Space p.d, cubicalRadius (i.1 - x') ≤ t18c4radR i ∧
        o9pcChainSum p D c εc R ω x' (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ≤
          ENNReal.ofReal (AHc * i11RawUnit p c (t18c4radR i) i.1 ω) := by
    intro i hi
    refine ⟨by have := hlev i hi; omega, ?_⟩
    obtain ⟨h1, h2, -, -⟩ := hgeoS i hi
    exact c7r3_site_of_labelEnv (hW'S i hi).2.1 h1 h2
  -- (E) and (O)
  obtain ⟨hE, hO⟩ := c7r4_premEO hc hg hω hmE hε hR hb S0 (fun i hi => (hgeoS i hi).2.2.1) hradS
    (fun i hi => (hunitS i hi).2) hWoS hCga hAHo hHm hβ
  -- (V)
  have hV : T18O13DeepVisit p (fun τ => (Q τ : Space p.d)) L S0 :=
    o16c7_deepVisit_of_labels _ L S0 (fun i hi => (hW'S i hi).2.2)
  refine ⟨b, hb, S0, ⟨hS0, hcount, hNk, hN, herr, hθL, ?_, hWS, hcertS, hsameS, hsepS, hunitS, hCS,
    hE, hO⟩, hV⟩
  intro i hi
  obtain ⟨t, ht, hG⟩ := hlabS i hi
  exact ⟨t, ht, c7r4_labelAt_mono hW'W hG⟩

/-! ## §13. F2: D3a's working crossing is not in C7's predicate; the extended predicate

D3a's label (`T18PDc3aLabelAt`, third component) carries the crossing of `[r, 2r]`, `r = 64^{j+1}`, in
the label's unit, and the heavy bin uses it for the upper unit bound (`t18pdc3c_charge_le_window`).
`t18pdc3a_labelGeometry` takes it from `T18PDc3aWorkCrossing`. C7's `t18WorkC7` has the crossings of
`[r/2, r]` and `[4r, 8r]` only, so the label geometry cannot run on `t18WorkC7o`. Repair: add D3a's
crossing as a sixth part. It is local on O3C7's domain (`[r, 2r]` lies in it) and its marginal is a
crossing marginal like the other two. -/

section F2

open LQGMetric.MetricGeometry

/-- D3a's working crossing at the label `(z, j)`: the shell `[r, 2r]`, `r = 64^{j+1}`, in the unit
`u(r, z)`. -/
def c7r4CrossD3a (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (aH : ℝ) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) : Prop :=
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)

/-- **The extended C7 working predicate** (F2's repair): §M's combined predicate and D3a's crossing. -/
def t18WorkC7x (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (h : Distribution p.d) (z : Space p.d) (j : ℤ) : Prop :=
  t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j ∧ c7r4CrossD3a p D c aH h z j

/-- The shell `[r, 2r]` lies in O3C7's domain at `(z, r)`. -/
theorem c7r4_mid_subset_V {d : ℕ} (K : T18C7Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    e24MiddleShell z r ⊆ (o3c7V K z r : Set (Space d)) := by
  have h := o3c7_cubAnn_subset_V K z (α := r) (β := 2 * r) hr ?_ ?_
  · exact h
  · have := K.h_band.1; nlinarith
  · have := K.h_band.2.2.1; nlinarith

/-- **D3a's crossing is local** on O3C7's domain, at O3C7's `(a, b)` (the template of
`o3c7_WorkC7_locality`, one crossing at shell radius = unit radius `r`). -/
theorem c7r4_crossD3a_locality (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (c : ℝ → ℝ) (aH : ℝ)
    (K : T18C7Consts) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => c7r4CrossD3a p D c aH h z j) := by
  obtain ⟨GD, hGD, hvD, hfD⟩ := t18wl_rule_good p D hDpre hBD
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hDpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hDpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h => GD h ∧
    (∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (D h).toExtMetric.IsLength
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hGD, hscale, hDpre.length (i11Law p) id hid.isLGFPlusCont] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hLrec : ∀ h, Good h → ∀ r z, (D (t18wlRec r z h)).toExtMetric.IsLength := by
    intro h hg r z
    have e : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := hg.2.1 (-sphereAvg h r z)
    rw [e]
    exact t18o3_isLength_scale _ _ _ hg.2.2
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hpos : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  refine ⟨fun z j => o3c7V K z ((64 : ℝ) ^ (j + 1)), fun _ j => (64 : ℝ) ^ (j + 1), Good,
    hGood, fun z j => o3c7_V_subset_ann K z j, fun _ j => hpos (j + 1),
    fun z j => o3c7_sphere_subset_ann K z j (by omega), ?_, ?_⟩
  · intro z j
    exact (o3c7_measurableSet_cross p hDpre.borel c z _ _ aH).nullMeasurableSet
  · rintro z j h h' hg hg' hrec
    show c7r4CrossD3a p D c aH h z j ↔ c7r4CrossD3a p D c aH h' z j
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hr0 : 0 < r := hpos (j + 1)
    have hrec' : restrictTo (o3c7V K z r) (t18wlRec r z h) =
        restrictTo (o3c7V K z r) (t18wlRec r z h') := hrec
    have hmidV := c7r4_mid_subset_V K z hr0
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU (t18o3_isCompact_cubAnn z r (2 * r))
      (o3c7V K z r).isOpen hmidV
    have hsD := hfD h h' hg.1 hg'.1 _ r z hrec' F hFV
    have hvh := hvD h hg.1 r z
    have hvh' := hvD h' hg'.1 r z
    unfold c7r4CrossD3a
    rw [o3c7_cross_iff_rec p D c z r r aH h hg.2.1, o3c7_cross_iff_rec p D c z r r aH h' hg'.2.1]
    exact t18o3_mslc_congr (hLrec h hg r z) (hLrec h' hg' r z) hvh hvh' z hr0 hKF hsD _

/-- **The extended predicate is local** (canonical rules; `o3c7o_holds` and D3a's crossing joined by
`o17loc_locality_and`). So `o16c7_hbadW_of_local` gives `hbadW` for it. -/
theorem c7r4_workX_locality (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) (Cga : ℝ) (M₀ : ℕ) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j) := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  exact o17loc_locality_and p (o3c7o_holds p hQ hD hDpre hE hEpre c aH aO K Θ hΘ Cga M₀)
    (c7r4_crossD3a_locality p hDpre (I13CanonicalBoundedBallsInput_holdsA H D hD) c aH K)

/-- **D3a's working-crossing hypothesis holds for the extended predicate** (`gOf = id`). -/
theorem c7r4_workCrossing_of_workX (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (ω : Distribution p.d) :
    T18PDc3aWorkCrossing (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω)
      (fun z j => t18WorkC7x p D E c aH aO K Θ Cga M₀ ω z j) (fun _ z => z) aH := by
  intro z j hz
  refine ⟨?_, hz.2⟩
  have h0 : cubicalRadius (z - z) = 0 := by
    rw [sub_self]; unfold cubicalRadius; simp
  rw [h0]
  positivity

/-- **The good levels of the extended predicate** (union bound, as `o17loc_goodLevel_union`): a good
level of `t18WorkC7o` at `q₁` where D3a's crossing fails with probability `≤ q₂` at every centre is a
good level of `t18WorkC7x` at `q₁ + q₂`. -/
theorem c7r4_goodLevelX_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) {j : ℤ}
    (hj : j ∈ t18pdbGoodLevels p q₁ (fun h z j => t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j))
    (hx : ∀ z : Space p.d, i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal q₂) :
    j ∈ t18pdbGoodLevels p (q₁ + q₂)
      (fun h z j => t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j) := by
  intro z
  have hsub : {h | ¬ t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j} ⊆
      {h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j} ∪ {h | ¬ c7r4CrossD3a p D c aH h z j} := by
    intro h hh
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    exact hh ⟨hno.1, hno.2⟩
  calc i11Law p {h | ¬ t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j}
      ≤ i11Law p ({h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j} ∪
          {h | ¬ c7r4CrossD3a p D c aH h z j}) := measure_mono hsub
    _ ≤ ENNReal.ofReal q₁ + ENNReal.ofReal q₂ :=
        (measure_union_le _ _).trans (add_le_add (hj z) (hx z))
    _ = ENNReal.ofReal (q₁ + q₂) := (ENNReal.ofReal_add hq₁ hq₂).symm

/-- **`hbadW` for the extended predicate `t18WorkC7x`** (F2's repair; `c7r4_hbadW`'s proof with
`c7r4_workX_locality` in place of `o3c7o_holds`). Same `q₀` order: fixed by `K₀`'s box constants. -/
theorem c7r4_hbadWX (p : Parameters) (hQ : 0 < Q p) (K₀ : T18C7Consts) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        K.a_f = K₀.a_f → K.b_f = K₀.b_f →
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        ∀ (Cga : ℝ) (M₀ : ℕ) (pUp : ℝ), 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c)
            (fun h z j => t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j)
            (t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j))
            AUp Lcap ρ ε R) ≤ pUp / 48 := by
  have ha : 0 < K₀.a_f / 128 := by have := K₀.h_af; positivity
  have hab : K₀.a_f / 128 < 64 * (Real.sqrt p.d * K₀.b_f + 1) := by
    have h1 := K₀.h_band.1
    have h2 : 0 ≤ Real.sqrt p.d * K₀.b_f := mul_nonneg (Real.sqrt_nonneg _)
      (by linarith [K₀.h_band.2.2.1])
    nlinarith
  obtain ⟨q₀, hq₀, H⟩ := o16c7_hbadW_of_local p hQ ha hab
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H⟩ := H D E hD hDpre hE hEpre c hc hprof
  refine ⟨AH₀, hAH₀, fun AUp hAUp aH aO K Θ haf hbf hctr Cga M₀ pUp hpUp Lcap ρ hρ => ?_⟩
  have hloc := c7r4_workX_locality p hQ hD hDpre hE hEpre c aH aO K Θ hctr Cga M₀
  rw [haf, hbf] at hloc
  exact H AUp hAUp _ hloc pUp hpUp Lcap ρ hρ

/-- **D3a's crossing has a small marginal** at a small charge (`T18F4CrossC7E` at shell ratio `ρ₁ = 1`,
proved from the profile bridge `c7r_profileBridge_holds`), uniformly in centre and level. -/
theorem c7r4_crossD3a_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc0 : ∀ r, 0 ≤ c r) (hc : I11RescalingProfile p E c) {q : ℝ} (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ aH : ℝ, aH ≤ a → ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal q := by
  obtain ⟨a, ha, H⟩ := c7r_crossE_of_bridge p (c7r_profileBridge_holds p) hQ hD hDpre hE hEpre c hc
    1 one_pos q hq
  refine ⟨a, ha, fun aH haH z j => le_trans (measure_mono ?_)
    (H ((64 : ℝ) ^ (j + 1)) (zpow_pos (by norm_num) _) z)⟩
  intro h hh hcr
  apply hh
  intro x y hx hy
  have hx' : cubicalRadius (x - z) = 1 * (64 : ℝ) ^ (j + 1) := by rw [one_mul]; exact hx
  have hy' : cubicalRadius (y - z) = 2 * (1 * (64 : ℝ) ^ (j + 1)) := by rw [one_mul]; exact hy
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcr x y hx' hy')
  exact mul_le_mul_of_nonneg_right haH (mul_nonneg (hc0 _) (Real.exp_pos _).le)

/-- **The six-part budget of the extended predicate** (F2's repair of §M3's five parts): each of the
five parts of `t18WorkC7o` and D3a's crossing failing with probability `≤ q₀/6` at every centre makes
`j` a good level of `t18WorkC7x` at `q₀`. -/
theorem c7r4_goodLevelX (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (j : ℤ)
    (h6 : ∀ z : Space p.d,
      i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal (q₀ / 6)) :
    j ∈ t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7x p D E c aH aO K Θ Cga M₀ h z j) := by
  have e : 5 * q₀ / 6 / 5 = q₀ / 6 := by ring
  have h5 := c7r4_goodLevel p D E c aH aO K Θ Cga M₀ (q₀ := 5 * q₀ / 6) (by positivity) j
    (fun z => by
      rw [e]
      exact ⟨(h6 z).1, (h6 z).2.1, (h6 z).2.2.1, (h6 z).2.2.2.1, (h6 z).2.2.2.2.1⟩)
  have := c7r4_goodLevelX_union p D E c aH aO K Θ Cga M₀ (by positivity)
    (by positivity : (0 : ℝ) ≤ q₀ / 6) h5 (fun z => (h6 z).2.2.2.2.2)
  rwa [show 5 * q₀ / 6 + q₀ / 6 = q₀ by ring] at this

end F2

/-! ## §14. F3: relocating a local predicate to nearby sites

The heavy bin needs lattice label sites; the C7 premise needs the working predicate at the label's own
site; the good levels quantify over every site. A predicate evaluated at a nearby lattice point,
`W'(h, z, j) := W(h, lat_j z, j)`, meets all three; its locality is the lemma below (the recentring at
`z` and at `lat_j z` differ by a constant on the conull set where sphere averages converge, the device
of `o17loc_locality_and`). -/

section F3

open LQGMetric.MetricGeometry

/-- **Relocation preserves locality**: if `W` is local at `(a, b)` and every `lat j z` lies within
`δ·64^j` of `z` (`0 ≤ δ < a < b`), then `z ↦ W(·, lat j z, j)` is local at `(a − δ, b + δ)`; domain the
whole annulus, recentring sphere of radius `(a + b)/2 · 64^j` about `z`. -/
theorem c7r4_locality_relocate (p : Parameters) {a b δ : ℝ} (hδ : 0 ≤ δ) (hδa : δ < a)
    (hab : a < b) {W : Distribution p.d → Space p.d → ℤ → Prop}
    (hW : T18PDbWorkingLocality p a b W) (lat : ℤ → Space p.d → Space p.d)
    (hlat : ∀ j z, ‖lat j z - z‖ ≤ δ * (64 : ℝ) ^ j) :
    T18PDbWorkingLocality p (a - δ) (b + δ) (fun h z j => W h (lat j z) j) := by
  obtain ⟨V₁, ρ₁, G₁, hG₁, hV₁, hρ₁, hS₁, hN₁, hF₁⟩ := hW
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hd1 : 1 ≤ p.d := by omega
  have hid := (i11_isNormalizedLGF_id p).1
  obtain ⟨Y, -, -, hY⟩ := hid.exists_ae_tendsto_sphereAvgSeq hd
  have hpos : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  have hann : ∀ z j, ann (lat j z) (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j) ⊆
      ann z ((a - δ) * (64 : ℝ) ^ j) ((b + δ) * (64 : ℝ) ^ j) := by
    intro z j x hx
    have h1 := norm_sub_le_norm_sub_add_norm_sub x (lat j z) z
    have h2 := norm_sub_le_norm_sub_add_norm_sub x z (lat j z)
    rw [norm_sub_rev z (lat j z)] at h2
    have h3 := hlat j z
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [sub_mul]; linarith
    · rw [add_mul]; linarith
  let V : Space p.d → ℤ → TopologicalSpace.Opens (Space p.d) := fun z j =>
    ⟨ann z ((a - δ) * (64 : ℝ) ^ j) ((b + δ) * (64 : ℝ) ^ j), isOpen_ann z _ _⟩
  refine ⟨V, fun _ j => (a + b) / 2 * (64 : ℝ) ^ j, fun h => G₁ h ∧
      (∀ r : ℝ, 0 < r → ∀ z, ∃ c, Tendsto (sphereAvgSeq h r z) atTop (𝓝 c)), ?_,
    fun z j => subset_rfl, fun z j => mul_pos (by linarith) (hpos j), ?_,
    fun z j => hN₁ (lat j z) j, ?_⟩
  · filter_upwards [hG₁, hY] with h h1 h3
    exact ⟨h1, fun r hr z => ⟨_, h3 r hr z⟩⟩
  · intro z j x hx
    rw [Metric.mem_sphere, dist_eq_norm] at hx
    refine ⟨?_, ?_⟩
    · rw [hx]; exact mul_lt_mul_of_pos_right (by linarith) (hpos j)
    · rw [hx]; exact mul_lt_mul_of_pos_right (by linarith) (hpos j)
  rintro z j h h' ⟨g1, gc⟩ ⟨g1', gc'⟩ hrec
  show W h (lat j z) j ↔ W h' (lat j z) j
  set g0 := lat j z with hg0
  set ρz := (a + b) / 2 * (64 : ℝ) ^ j with hρz
  set k := addConst h (-sphereAvg h ρz z) with hkdef
  set k' := addConst h' (-sphereAvg h' ρz z) with hk'def
  have hrecV : restrictTo (V z j) k = restrictTo (V z j) k' := hrec
  have hle : V₁ g0 j ≤ V z j := fun x hx => hann z j (hV₁ g0 j hx)
  have hSV : Metric.sphere g0 |ρ₁ g0 j| ⊆ (V z j : Set (Space p.d)) := by
    rw [abs_of_pos (hρ₁ g0 j)]
    exact fun x hx => hann z j (hS₁ g0 j hx)
  have havg : sphereAvg k (ρ₁ g0 j) g0 = sphereAvg k' (ρ₁ g0 j) g0 :=
    t18wl_sphereAvg_congr hrecV hSV
  have hshift : ∀ m : Distribution p.d,
      (∀ r : ℝ, 0 < r → ∀ z, ∃ c, Tendsto (sphereAvgSeq m r z) atTop (𝓝 c)) →
      addConst m (-sphereAvg m (ρ₁ g0 j) g0) =
        addConst (addConst m (-sphereAvg m ρz z))
          (-sphereAvg (addConst m (-sphereAvg m ρz z)) (ρ₁ g0 j) g0) := by
    intro m hm
    obtain ⟨c, hc⟩ := hm (ρ₁ g0 j) (hρ₁ g0 j) g0
    rw [sphereAvg_addConst_of_tendsto hd1 hc, addConst_addConst]
    congr 1
    ring
  have hrec1 : e24Recentered (V₁ g0 j) g0 (ρ₁ g0 j) h =
      e24Recentered (V₁ g0 j) g0 (ρ₁ g0 j) h' := by
    show restrictTo (V₁ g0 j) (addConst h (-sphereAvg h (ρ₁ g0 j) g0)) =
      restrictTo (V₁ g0 j) (addConst h' (-sphereAvg h' (ρ₁ g0 j) g0))
    rw [hshift h gc, hshift h' gc', ← hkdef, ← hk'def, havg]
    exact o17loc_restrictTo_addConst_congr (restrictTo_eq_of_le hle hrecV) _
  exact hF₁ g0 j h h' g1 g1' hrec1

/-- **The relocated extended predicate** (F2 + F3): `t18WorkC7x` at the nearby site `lat j z`. -/
def t18WorkC7xL (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) : Prop :=
  t18WorkC7x p D E c aH aO K Θ Cga M₀ h (lat j z) j

/-- O3C7's pair `(a, b)` shrunk by `δ = a_f/256`: still `0 < a' < b'`. -/
theorem c7r4_relocPair (d : ℕ) (K : T18C7Consts) :
    0 ≤ K.a_f / 256 ∧ K.a_f / 256 < K.a_f / 128 ∧
      K.a_f / 128 < 64 * (Real.sqrt d * K.b_f + 1) ∧
      0 < K.a_f / 128 - K.a_f / 256 ∧
      K.a_f / 128 - K.a_f / 256 < 64 * (Real.sqrt d * K.b_f + 1) + K.a_f / 256 := by
  have ha := K.h_af
  have h1 := K.h_band.1
  have h2 : 0 ≤ Real.sqrt d * K.b_f := mul_nonneg (Real.sqrt_nonneg _)
    (by linarith [K.h_band.2.2.1])
  refine ⟨by positivity, by linarith, by nlinarith, by linarith, by nlinarith⟩

/-- **The relocated extended predicate is local** at `(a_f/128 − a_f/256, 64(√d b_f + 1) + a_f/256)`,
for every `lat` within `a_f/256 · 64^j` of the identity. -/
theorem c7r4_workXL_locality (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d)
    (hlat : ∀ j z, ‖lat j z - z‖ ≤ K.a_f / 256 * (64 : ℝ) ^ j) :
    T18PDbWorkingLocality p (K.a_f / 128 - K.a_f / 256)
      (64 * (Real.sqrt p.d * K.b_f + 1) + K.a_f / 256)
      (fun h z j => t18WorkC7xL p D E c aH aO K Θ Cga M₀ lat h z j) := by
  obtain ⟨hδ, hδa, hab, -, -⟩ := c7r4_relocPair p.d K
  exact c7r4_locality_relocate p hδ hδa hab
    (c7r4_workX_locality p hQ hD hDpre hE hEpre c aH aO K Θ hΘ Cga M₀) lat hlat

/-- **`hbadW` for the relocated extended predicate** (the record's `Work` on F2 + F3's route): O4's `q₀`
at the shrunk pair, fixed by `K₀`'s box constants; then every `K` agreeing with `K₀` on `a_f, b_f`,
every contract-satisfying template family, every `Cga, M₀` and every `lat` within `a_f/256 · 64^j`. -/
theorem c7r4_hbadWL (p : Parameters) (hQ : 0 < Q p) (K₀ : T18C7Consts) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        K.a_f = K₀.a_f → K.b_f = K₀.b_f →
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        ∀ (Cga : ℝ) (M₀ : ℕ) (lat : ℤ → Space p.d → Space p.d),
        (∀ j z, ‖lat j z - z‖ ≤ K₀.a_f / 256 * (64 : ℝ) ^ j) →
        ∀ (pUp : ℝ), 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c)
            (fun h z j => t18WorkC7xL p D E c aH aO K Θ Cga M₀ lat h z j)
            (t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7xL p D E c aH aO K Θ Cga M₀ lat h z j))
            AUp Lcap ρ ε R) ≤ pUp / 48 := by
  obtain ⟨-, -, -, ha, hab⟩ := c7r4_relocPair p.d K₀
  obtain ⟨q₀, hq₀, H⟩ := o16c7_hbadW_of_local p hQ ha hab
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H⟩ := H D E hD hDpre hE hEpre c hc hprof
  refine ⟨AH₀, hAH₀, fun AUp hAUp aH aO K Θ haf hbf hctr Cga M₀ lat hlat pUp hpUp Lcap ρ hρ => ?_⟩
  have hlat' : ∀ j z, ‖lat j z - z‖ ≤ K.a_f / 256 * (64 : ℝ) ^ j := by rw [haf]; exact hlat
  have hloc := c7r4_workXL_locality p hQ hD hDpre hE hEpre c aH aO K Θ hctr Cga M₀ lat hlat'
  rw [haf, hbf] at hloc
  exact H AUp hAUp _ hloc pUp hpUp Lcap ρ hρ

/-- Good levels survive relocation (`∀ z` covers the relocated sites). -/
theorem c7r4_goodLevel_relocate (p : Parameters) {q₀ : ℝ}
    {W : Distribution p.d → Space p.d → ℤ → Prop} (lat : ℤ → Space p.d → Space p.d) {j : ℤ}
    (hj : j ∈ t18pdbGoodLevels p q₀ W) :
    j ∈ t18pdbGoodLevels p q₀ (fun h z j => W h (lat j z) j) :=
  fun z => hj (lat j z)

/-- **D3a's working crossing for the relocated predicate at `gOf = lat`** (the site within `64^j/2`,
the crossing at the site from `t18WorkC7x`'s sixth part). -/
theorem c7r4_workCrossing_of_workXL (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hlat : ∀ j z, ‖lat j z - z‖ ≤ δ * (64 : ℝ) ^ j) (ω : Distribution p.d) :
    T18PDc3aWorkCrossing (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω)
      (fun z j => t18WorkC7xL p D E c aH aO K Θ Cga M₀ lat ω z j) lat aH := by
  intro z j hz
  refine ⟨?_, hz.2⟩
  have h1 := t18pdc3a_cubicalRadius_le_norm (z - lat j z)
  rw [norm_sub_rev] at h1
  have h2 := hlat j z
  have h3 : δ * (64 : ℝ) ^ j ≤ (64 : ℝ) ^ j / 2 := by
    have := zpow_pos (by norm_num : (0 : ℝ) < 64) j
    nlinarith
  linarith

end F3

/-! ## §15. P1's premise producer at a general site map (F3's route) -/

/-- The strengthened predicate at a general site map: the record's `Work` at `(z, j)`, the
environment at the site `gOf j z`, and a visit of the path's crossing portion `[u, v]` within
`r/4 = 64^{j+1}/4` of the site (the portion, not all of `[0, L]`: it puts the site in the band
`9R/8 ≤ ρ ≤ 15R/8`, which the grid's `hvanR` needs). -/
def c7r4WorkVG {d : ℕ} (Work : Space d → ℤ → Prop) (Env : Space d → ℤ → Prop)
    (gOf : ℤ → Space d → Space d) (P : ℝ → Space d) (u v : ℝ) : Space d → ℤ → Prop :=
  fun z j => Work z j ∧ Env (gOf j z) (j + 1) ∧
    ∃ τ ∈ Icc u v, cubicalRadius (P τ - gOf j z) < (64 : ℝ) ^ (j + 1) / 4

/-- `o16c7_labelGeometryEnvV`'s output at a general site map moving every point by at most `64^j/2`
(as `lat` does) is a label of the strengthened predicate. -/
theorem c7r4_labelAt_workVG {d : ℕ} {A : ExtMetric (Space d)} {s : ℝ → Space d → ℝ}
    {Work : Space d → ℤ → Prop} {Env : Space d → ℤ → Prop} {gOf : ℤ → Space d → Space d}
    {G : Set ℤ} {aH AH ε R C b r₀ : ℝ} {N n : ℕ} {P : ℝ → Space d} {L u v t : ℝ} {j : ℤ}
    {g : Space d} (hnear : ∀ z j, cubicalRadius (z - gOf j z) ≤ (64 : ℝ) ^ j / 2)
    (ht : t ∈ Icc u v)
    (H : T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N n P L u v t j g ∧
      Env g (j + 1) ∧ ∃ z : Space d, cubicalRadius (P t - z) < (64 : ℝ) ^ j / 2 ∧ gOf j z = g) :
    T18PDc3aLabelAt A s (c7r4WorkVG Work Env gOf P u v) gOf G aH AH ε R C b r₀ N n P L u v
      t j g := by
  obtain ⟨⟨⟨hj, hj1, z, hw, hz⟩, rest⟩, henv, z', hz', hz'g⟩ := H
  have hvisg : cubicalRadius (P t - g) < (64 : ℝ) ^ (j + 1) / 4 := by
    have h1 := cubicalRadius_sub_le (P t) z' g
    have h2 := hnear z' j
    rw [hz'g] at h2
    have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
      rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
    have hj0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    rw [h64]; linarith
  refine ⟨⟨hj, hj1, z, ⟨hw, by rw [hz]; exact henv, t, ht, by rw [hz]; exact hvisg⟩, hz⟩, rest⟩


/-- A label at a site map through which `Work` factors is a label at `gOf = id` (the premise's form). -/
theorem c7r4_labelAt_toId {d : ℕ} {A : ExtMetric (Space d)} {s : ℝ → Space d → ℝ}
    {Work : Space d → ℤ → Prop} {gOf : ℤ → Space d → Space d}
    (hfac : ∀ z j, Work z j → Work (gOf j z) j) {G : Set ℤ} {aH AH ε R C b r₀ : ℝ} {N n : ℕ}
    {P : ℝ → Space d} {L u v t : ℝ} {j : ℤ} {g : Space d}
    (H : T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N n P L u v t j g) :
    T18PDc3aLabelAt A s Work (fun _ z => z) G aH AH ε R C b r₀ N n P L u v t j g := by
  obtain ⟨⟨hj, hj1, z, hw, hz⟩, rest⟩ := H
  exact ⟨⟨hj, hj1, g, by rw [← hz]; exact hfac z j hw, rfl⟩, rest⟩

/-- **P1's premise producer at a general site map** (`c7r4_premC7pc_of_labels` on F3's route): the
record's `Work` holds at the label site `gOf j z` through `hWorkC7o`, factors through `gOf` (`hfac`,
for the premise's `gOf = id` label), and `gOf` lands on the lattice (`hWorkSite`) within `64^j/2`
(`hnear`, every point). The deep visit comes out at `r/4` directly. -/
theorem c7r4_premC7pc_of_labelsG (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    (R : ℝ) (k : ℕ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (Cga : ℝ) (M₀ : ℕ) (εc AHc AHo ν mE θ₀ : ℝ)
    (Work : Space p.d → ℤ → Prop) (gOf : ℤ → Space p.d → Space p.d) (G : Set ℤ) {AH ε Cw bw r₀ L u v : ℝ} {Nm nm N₂ n₂ : ℕ}
    (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L)
    (hunitQ : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (M : ℕ) [NeZero M] (J : ℕ)
    (grid : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (profL : T18C4Lab p.d → Fin J) (idx : ℤ × Space p.d → Fin p.d → ℤ) (mesh : ℤ → ℝ)
    {B₀ ℓ₀ v₀ Lcap wm a Ccmp Lc : ℝ}
    (hWorkC7o : ∀ z j, Work z j → t18WorkC7o p D E c aH aO K Θ Cga M₀ ω (gOf j z) j)
    (hWorkSite : ∀ z j, Work z j → gOf j z = gridPoint (mesh (j + 1)) (idx (j, gOf j z)))
    (hfac : ∀ z j, Work z j → Work (gOf j z) j)
    (hnear : ∀ z j, cubicalRadius (z - gOf j z) ≤ (64 : ℝ) ^ j / 2)
    (hu0 : 0 ≤ u) (huv' : u < v) (hvL : v ≤ L)
    (hbandUV : ∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (Q τ : Space p.d) ∧
      cubicalRadius (Q τ : Space p.d) ≤ 13 * R / 8)
    (hlabels : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space p.d,
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work gOf G
        aH AH ε R Cw bw r₀ N₂ n₂ (fun τ => (Q τ : Space p.d)) L u v t j g ∧
      o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω g (j + 1) ∧
      ∃ z : Space p.d, cubicalRadius ((Q t : Space p.d) - z) < (64 : ℝ) ^ j / 2 ∧ gOf j z = g)
    (hlen : ∀ a ∈ Icc 0 L, ∀ c ∈ Icc 0 L, a ≤ c →
      (D ω).toExtMetric ((Q a : Space p.d), (Q c : Space p.d)) ≤ ENNReal.ofReal (c - a))
    (hLo : ω ∉ t18pdc3cLoEvent p c B₀ ε R)
    (hgrid : ∀ t j g kk, T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work
        gOf G aH AH ε R Cw bw r₀ N₂ n₂ (fun τ => (Q τ : Space p.d)) L u v t j g →
      9 * R / 8 ≤ cubicalRadius g → cubicalRadius g ≤ 15 * R / 8 →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ grid (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, g))) (profL (g, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)))
    (hbw : 1 < bw) (hr₀ : 0 < r₀) (hbr₀ : bw * r₀ ≤ R / 16)
    (hshellm : ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      nm ≤ ((Finset.range Nm).filter fun k =>
        t18pdc3aShellGood (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Cw bw r₀ w k).card)
    (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hε32 : 32 * ε ≤ 1)
    (hR : 0 < R) (haH : 0 < aH) (hCw : 0 ≤ Cw) (hLcap : L ≤ Lcap * i11RawUnit p c R 0 ω)
    (hwinr : 2 * (ε * R) ≤ r₀ / bw ^ N₂) (hwin : (Cw / (1 + Cw)) ^ n₂ * Lcap ≤ aH * ε ^ θ₀)
    (hAH : 0 < AH) (hS : 0 < i11RawUnit p c R 0 ω) (hℓ₀ : 0 < ℓ₀)
    (huv : ℓ₀ * i11RawUnit p c R 0 ω ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * AH * t18pdc3cCB (Fintype.card (Fin p.d → ZMod M)) J B₀))
    (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    (ha : 0 < a) (hLc : ℓ₀ * i11RawUnit p c R 0 ω ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * ((Cw / (1 + Cw)) ^ n₂ * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallNm : (2 * ((Cw / (1 + Cw)) ^ nm * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ Ccmp * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀)
    -- (E), (O), and the level gap below the mesoscopic top
    (hω : ω ∉ c7EscGEventB p D c ν θ₀ (2 * mE) ε R) (hmE : 0 ≤ mE)
    (hν0 : 0 ≤ ν) (hgap : 3 ≤ (1 - ν) * Real.logb 64 ε⁻¹)
    (hCga : 0 ≤ Cga) (hAHo : 0 ≤ AHo) (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm)
    (hβ : K.βm ≤ t18o17β Cga) :
    ∃ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε, ∃ S0 : Finset (T18C4Lab p.d),
      T18CoreBuilderPremC7pc p D E ω R k c Θ aH aO K εc AHc AHo ν mE Work G AH ε Cw bw r₀ Nm nm
        (fun τ => (Q τ : Space p.d)) L u v b S0 (grid b) profL B₀ v₀ wm a Ccmp Lc ∧
      T18O13DeepVisit p (fun τ => (Q τ : Space p.d)) L S0 := by
  set A := (D ω).toExtMetric with hA
  set s : ℝ → Space p.d → ℝ := fun r z => i11RawUnit p c r z ω with hs
  set W' := c7r4WorkVG Work (fun g J => o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω g J) gOf
    (fun τ => (Q τ : Space p.d)) u v with hW'
  set lab := t18c4lab D E Θ ω with hlabdef
  have hlab : Function.Injective lab := t18c4lab_injective D E Θ ω
  have hW'W : ∀ z j, W' z j → Work z j := fun z j h => h.1
  -- what a label of the strengthened predicate carries at its own site
  have hAt : ∀ {N n : ℕ} {t : ℝ} {j : ℤ} {g : Space p.d},
      T18PDc3aLabelAt A s W' gOf G aH AH ε R Cw bw r₀ N n (fun τ => (Q τ : Space p.d)) L u v t j g →
      t18WorkC7o p D E c aH aO K Θ Cga M₀ ω g j ∧
        o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω g (j + 1) ∧
        (∃ τ ∈ Icc u v, cubicalRadius ((Q τ : Space p.d) - g) < (64 : ℝ) ^ (j + 1) / 4) ∧
        g = gridPoint (mesh (j + 1)) (idx (j, g)) := by
    intro N n t j g hG
    obtain ⟨z, hz, hzg⟩ := hG.1.2.2
    subst hzg
    exact ⟨hWorkC7o z j hz.1, hz.2.1, hz.2.2, hWorkSite z j hz.1⟩
  have hcertW : ∀ g j, t18WorkC7o p D E c aH aO K Θ Cga M₀ ω g j →
      ∃ kk : ℕ, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) := by
    intro g j hw
    obtain ⟨kk, hk, -⟩ := hw.1.1
    exact ⟨kk, hk⟩
  have hspecOf : ∀ t j g, T18PDc3aLabelAt A s W' gOf G aH AH ε R Cw bw r₀ N₂ n₂
      (fun τ => (Q τ : Space p.d)) L u v t j g →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (lab (j, g)) ∧
        ∀ k' < t18c4K D E Θ ω j g, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k') :=
    fun t j g hG => t18c4K_spec D E Θ ω (hcertW g j (hAt hG).1)
  have hε1 : ε ≤ 1 := by linarith
  have hlo := t18pdc3c_hlo_of_not_event p c hε1 hR hLo A W' gOf G aH AH Cw bw r₀ L u v
    N₂ n₂ (fun τ => (Q τ : Space p.d))
  have hlabelsW : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space p.d,
      T18PDc3aLabelAt A s W' gOf G aH AH ε R Cw bw r₀ N₂ n₂
        (fun τ => (Q τ : Space p.d)) L u v t j g := by
    intro t ht
    obtain ⟨j, g, H⟩ := hlabels t ht
    have htuv : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨j, g, c7r4_labelAt_workVG hnear htuv H⟩
  -- the band of a strengthened label's site (its visit lies on the crossing portion)
  have hεRb : ε * R ≤ R / 32 := by
    have := mul_le_mul_of_nonneg_right hε32 hR.le
    linarith only [this]
  have hbandG : ∀ {N n : ℕ} {t : ℝ} {j : ℤ} {g : Space p.d},
      T18PDc3aLabelAt A s W' gOf G aH AH ε R Cw bw r₀ N n (fun τ => (Q τ : Space p.d)) L u v t j g →
      9 * R / 8 ≤ cubicalRadius g ∧ cubicalRadius g ≤ 15 * R / 8 := by
    intro N n t j g hG
    obtain ⟨τ, hτ, hvis⟩ := (hAt hG).2.2.1
    have hr : (64 : ℝ) ^ (j + 1) ≤ ε * R := hG.1.2.1.2
    obtain ⟨hb1, hb2⟩ := hbandUV τ hτ
    have h1 := cubicalRadius_sub_le (Q τ : Space p.d) g 0
    have h2 := cubicalRadius_sub_le g (Q τ : Space p.d) 0
    rw [sub_zero, sub_zero] at h1 h2
    rw [cubicalRadius_sub_comm] at h2
    have hvis' : cubicalRadius ((Q τ : Space p.d) - g) < (64 : ℝ) ^ (j + 1) / 4 := hvis
    exact ⟨by linarith only [h1, hb1, hvis', hr, hεRb, hR], by linarith only [h2, hb2, hvis', hr, hεRb, hR]⟩
  obtain ⟨b, hb, S0, hS0, hcount, hNk, hN, herr, hθL, Λ, hΛS, hlabΛ, hsame, hsepΛ, hunit⟩ :=
    c7r4_heavyBin_twoWindow (Lab := T18C4Lab p.d) A s W' gOf G Q hgeo hunitQ hcont
      hbw hr₀ hbr₀ hshellm lab hlab M J hB₀ hθ₀ hε hεe hε32 hR hu0 huv' hvL hlabelsW idx mesh
      (fun jg => profL (lab jg)) grid
      (fun t j g hG => (hAt hG).2.2.2)
      (fun t j g hG => hgrid t j g _ (c7r4_labelAt_mono hW'W hG) (hbandG hG).1 (hbandG hG).2
        (hspecOf t j g hG).1 (hspecOf t j g hG).2)
      hlo hlen haH hCw hLcap hwinr hwin hAH hS hℓ₀ huv hv₀ hmesh hsep (k := k) (Ccmp := Ccmp) ha
      hLc hsmallk hsmallN hsmallNm hsmallE hsmallθ
  have hmem : ∀ i ∈ S0, ∃ jg ∈ Λ, lab jg = i := by
    intro i hi
    rw [hΛS] at hi
    obtain ⟨jg, hjg, he⟩ := Finset.mem_map.mp hi
    exact ⟨jg, hjg, he⟩
  have hlabS : ∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt A s W' gOf G aH AH ε R Cw bw r₀ Nm nm
        (fun τ => (Q τ : Space p.d)) L u v t i.2.1 i.1 := by
    intro i hi
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨t, ht, hG, -⟩ := hlabΛ jg hjg
    exact ⟨t, ht, hG⟩
  have hAtS : ∀ i ∈ S0, t18WorkC7o p D E c aH aO K Θ Cga M₀ ω i.1 i.2.1 ∧
      o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω i.1 (i.2.1 + 1) ∧
      (∃ τ ∈ Icc 0 L, cubicalRadius ((Q τ : Space p.d) - i.1) < (64 : ℝ) ^ (i.2.1 + 1) / 4) := by
    intro i hi
    obtain ⟨t, -, hG⟩ := hlabS i hi
    obtain ⟨τ, hτ, hvis⟩ := (hAt hG).2.2.1
    exact ⟨(hAt hG).1, (hAt hG).2.1, τ, ⟨hu0.trans hτ.1, hτ.2.trans hvL⟩, hvis⟩
  have hcertS : ∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i := by
    intro i hi
    have hw := (hAtS i hi).1
    obtain ⟨jg, -, rfl⟩ := hmem i hi
    exact (t18c4K_spec D E Θ ω (hcertW jg.2 jg.1 hw)).1
  have hWoS : ∀ i ∈ S0, t18WorkC7o p D E c aH aO K Θ Cga M₀ ω i.1 i.2.1 := fun i hi =>
    (hAtS i hi).1
  have hWS : ∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1 := fun i hi => (hWoS i hi).1
  have hsameS : ∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i' := by
    intro i hi i' hi'
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨jg', hjg', rfl⟩ := hmem i' hi'
    exact hsame jg hjg jg' hjg'
  have hsepS : ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1) := by
    intro i hi i' hi' hne
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨jg', hjg', rfl⟩ := hmem i' hi'
    exact hsepΛ jg hjg jg' hjg' (fun h => hne (h ▸ rfl))
  have hunitS : ∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω := by
    intro i hi
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    exact hunit jg hjg
  have hgeoS : ∀ i ∈ S0, 9 * R / 8 ≤ cubicalRadius i.1 ∧ cubicalRadius i.1 ≤ 15 * R / 8 ∧
      cubicalRadius i.1 ≤ 2 * R ∧ (64 : ℝ) ^ (i.2.1 + 1) ≤ ε * R := by
    intro i hi
    obtain ⟨t, ht, hG⟩ := hlabS i hi
    obtain ⟨⟨-, hj1, -⟩, hvis, -, -, -, -, -, hg2, -⟩ := hG
    have hr : (64 : ℝ) ^ (i.2.1 + 1) ≤ ε * R := hj1.2
    have hvis' : cubicalRadius ((Q t : Space p.d) - i.1) < (64 : ℝ) ^ (i.2.1 + 1) / 2 := hvis
    have htuv : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hb1, hb2⟩ := hbandUV t htuv
    have h1 := cubicalRadius_sub_le (Q t : Space p.d) i.1 0
    have h2 := cubicalRadius_sub_le i.1 (Q t : Space p.d) 0
    rw [sub_zero, sub_zero] at h1 h2
    rw [cubicalRadius_sub_comm] at h2
    have hεR : ε * R ≤ R / 32 := by nlinarith
    exact ⟨by linarith, by linarith, hg2, hr⟩
  have hlev : ∀ i ∈ S0, i.2.1 + 1 + 2 ≤ t18MesoLevel R (c7Nν ε ν) := by
    intro i hi
    have hε1' : ε < 1 := by linarith
    have := escC7_level_gap hε hε1' hν0 hR (hgeoS i hi).2.2.2
    have h1 : (1 : ℝ) < (((t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 1) : ℤ)) : ℝ) := by linarith
    have h2 : (1 : ℤ) < t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 1) := by exact_mod_cast h1
    omega
  have hradS : ∀ i ∈ S0, 8 * t18c4radR i ≤ t18MesoRadius R (c7Nν ε ν) := by
    intro i hi
    have hpow : (64 : ℝ) ^ (i.2.1 + 1 + 2) ≤ (64 : ℝ) ^ t18MesoLevel R (c7Nν ε ν) :=
      zpow_le_zpow_right₀ (by norm_num) (hlev i hi)
    rw [zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)] at hpow
    have hj : (0 : ℝ) < (64 : ℝ) ^ (i.2.1 + 1) := zpow_pos (by norm_num) _
    unfold t18c4radR t18MesoRadius
    norm_num at hpow
    linarith
  have hCS : ∀ i ∈ S0, i.2.1 + 2 < t18MesoLevel R (c7Nν ε ν) ∧
      ∃ x' : Space p.d, cubicalRadius (i.1 - x') ≤ t18c4radR i ∧
        o9pcChainSum p D c εc R ω x' (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ≤
          ENNReal.ofReal (AHc * i11RawUnit p c (t18c4radR i) i.1 ω) := by
    intro i hi
    refine ⟨by have := hlev i hi; omega, ?_⟩
    obtain ⟨h1, h2, -, -⟩ := hgeoS i hi
    exact c7r3_site_of_labelEnv (hAtS i hi).2.1 h1 h2
  obtain ⟨hE, hO⟩ := c7r4_premEO hc hg hω hmE hε hR hb S0 (fun i hi => (hgeoS i hi).2.2.1) hradS
    (fun i hi => (hunitS i hi).2) hWoS hCga hAHo hHm hβ
  have hV : T18O13DeepVisit p (fun τ => (Q τ : Space p.d)) L S0 := fun i hi => (hAtS i hi).2.2
  refine ⟨b, hb, S0, ⟨hS0, hcount, hNk, hN, herr, hθL, ?_, hWS, hcertS, hsameS, hsepS, hunitS, hCS,
    hE, hO⟩, hV⟩
  intro i hi
  obtain ⟨t, ht, hG⟩ := hlabS i hi
  exact ⟨t, ht, c7r4_labelAt_toId hfac (c7r4_labelAt_mono hW'W hG)⟩

/-! ## §16. F3's lattice map: nearest lattice point, idempotent, within `δ·64^j` -/

/-- The nearest point of the lattice of mesh `mesh (j + 1)` (coordinatewise rounding). -/
def c7r4Lat {d : ℕ} (mesh : ℤ → ℝ) (j : ℤ) (z : Space d) : Space d :=
  gridPoint (mesh (j + 1)) (fun i => round (z i / mesh (j + 1)))

/-- The lattice index of a site at level `j` (the heavy bin's `idx`). -/
def c7r4Idx {d : ℕ} (mesh : ℤ → ℝ) (jg : ℤ × Space d) : Fin d → ℤ :=
  fun i => round (jg.2 i / mesh (jg.1 + 1))

/-- The lattice map is idempotent. -/
theorem c7r4Lat_idem {d : ℕ} {mesh : ℤ → ℝ} (hm : ∀ j, 0 < mesh j) (j : ℤ) (z : Space d) :
    c7r4Lat mesh j (c7r4Lat mesh j z) = c7r4Lat mesh j z := by
  have hm0 := (hm (j + 1)).ne'
  unfold c7r4Lat
  congr 1
  funext i
  simp only [gridPoint]
  rw [mul_div_cancel_right₀ _ hm0, round_intCast]

/-- The lattice map lands on the heavy bin's lattice: `lat j z = gridPoint (mesh (j+1)) (idx (j, lat j z))`. -/
theorem c7r4Lat_site {d : ℕ} {mesh : ℤ → ℝ} (hm : ∀ j, 0 < mesh j) (j : ℤ) (z : Space d) :
    c7r4Lat mesh j z = gridPoint (mesh (j + 1)) (c7r4Idx mesh (j, c7r4Lat mesh j z)) :=
  (c7r4Lat_idem hm j z).symm

/-- The lattice map moves a point by at most half the mesh in every coordinate. -/
theorem c7r4Lat_near {d : ℕ} {mesh : ℤ → ℝ} (hm : ∀ j, 0 < mesh j) (j : ℤ) (z : Space d) :
    cubicalRadius (z - c7r4Lat mesh j z) ≤ mesh (j + 1) / 2 := by
  have hu := hm (j + 1)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [c7r4Lat, gridPoint, PiLp.sub_apply, Real.norm_eq_abs]
  have h1 := abs_sub_round (z i / mesh (j + 1))
  have : z i - (round (z i / mesh (j + 1)) : ℝ) * mesh (j + 1) =
      (z i / mesh (j + 1) - round (z i / mesh (j + 1))) * mesh (j + 1) := by
    field_simp
  rw [this, abs_mul, abs_of_pos hu]
  nlinarith [abs_nonneg (z i / mesh (j + 1) - round (z i / mesh (j + 1)))]

/-- F3's mesh: `mesh (j + 1) = 2δ·64^j/√d`. -/
def c7r4Mesh (d : ℕ) (δ : ℝ) (j : ℤ) : ℝ := 2 * δ * (64 : ℝ) ^ (j - 1) / Real.sqrt d

/-- **F3's lattice design** (`d ≥ 1`, `0 < δ ≤ 1/2`): the mesh is positive; the lattice map is within
`δ·64^j` in norm (the relocation's `hlat`) and within `64^j/2` cubically (D3a's `hnear`); and `M` colours
separate same-coloured sites of the heavy bin once `M > 64·wm·√d/δ`. -/
theorem c7r4Mesh_spec {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (∀ j, 0 < c7r4Mesh d δ j) ∧
    (∀ j (z : Space d), ‖c7r4Lat (c7r4Mesh d δ) j z - z‖ ≤ δ * (64 : ℝ) ^ j) ∧
    (∀ j (z : Space d), cubicalRadius (z - c7r4Lat (c7r4Mesh d δ) j z) ≤ (64 : ℝ) ^ j / 2) ∧
    (∀ (wm : ℝ) (M : ℕ), 64 * wm * Real.sqrt d / δ < M →
      ∀ j, 2 * wm * (64 : ℝ) ^ j < M * c7r4Mesh d δ j) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hsd1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hpos : ∀ j, 0 < c7r4Mesh d δ j := fun j => by
    unfold c7r4Mesh; have := zpow_pos (by norm_num : (0 : ℝ) < 64) (j - 1); positivity
  have hm1 : ∀ j : ℤ, c7r4Mesh d δ (j + 1) = 2 * δ * (64 : ℝ) ^ j / Real.sqrt d := fun j => by
    unfold c7r4Mesh; rw [show j + 1 - 1 = j by ring]
  refine ⟨hpos, fun j z => ?_, fun j z => ?_, fun wm M hM j => ?_⟩
  · calc ‖c7r4Lat (c7r4Mesh d δ) j z - z‖
        ≤ Real.sqrt d * cubicalRadius (c7r4Lat (c7r4Mesh d δ) j z - z) :=
          norm_le_sqrt_mul_cubicalRadius _
      _ = Real.sqrt d * cubicalRadius (z - c7r4Lat (c7r4Mesh d δ) j z) := by
          rw [cubicalRadius_sub_comm]
      _ ≤ Real.sqrt d * (c7r4Mesh d δ (j + 1) / 2) :=
          mul_le_mul_of_nonneg_left (c7r4Lat_near hpos j z) hsd.le
      _ = δ * (64 : ℝ) ^ j := by rw [hm1]; field_simp
  · refine (c7r4Lat_near hpos j z).trans ?_
    rw [hm1]
    have hj := zpow_pos (by norm_num : (0 : ℝ) < 64) j
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have hj := zpow_pos (by norm_num : (0 : ℝ) < 64) (j - 1)
    have h64 : (64 : ℝ) ^ j = 64 * (64 : ℝ) ^ (j - 1) := by
      rw [show j = (j - 1) + 1 by ring, zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring_nf
    unfold c7r4Mesh
    rw [div_lt_iff₀ hδ] at hM
    rw [h64, mul_div_assoc', lt_div_iff₀ hsd]
    nlinarith

/-! ## §17. P1: `hlabCR` at C7d from the realization facts, the builder and the span event -/

open Classical in
/-- **P1's link, the record C7d's `hlabCR` shape** (C4's `t18pdc3c_hlabCR_of_buildC4` on F1–F3's route).
At every antecedent: the common path is a geodesic; D3a's label geometry with O9-PC's environment
(`o16c7_labelGeometryEnvV`) runs at the **deep** depth `(N₂ ε, n₂ ε)` at a site map `gOf` (F3);
the general premise producer (`c7r4_premC7pc_of_labelsG`) gives the builder premise at the **meso**
depth `(N ε, n ε)` and the deep visit; the H-builder field (`T18PDc3cCoreBuilderFieldC7H`, proved as
`o16c7_o13c7bVH_holds`) gives the C7 core, and the allowed span event (`T18SurvivorSpanEventC7A`, from
`t18F4_o11C7pc`) its span clause at the core's `Hsep` (`o16c7_allowed_of_o11`). The realization
facts off `Ex` (macro crossing, the three shell counts, O9-PC's per-centre event, the unit floor, the
escape event) enter through `hExF`. -/
theorem c7r4_hlabCR_of_parts (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (hc0 : ∀ r, 0 ≤ c r) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4)
    (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (Gp : Set ℤ) (hGp : Gp ⊆ t18pdaProfLevels p D E c ARev pRev σ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (Cga : ℝ) (M₀ : ℕ)
    (εc AHc AHo ν mE : ℝ) (ℓ Cw bw r₁ : ℝ) (n₁ N₁ : ℕ) (n N n₂ N₂ : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ)
    -- F3's site map and the working predicate's design
    (gOf : ℤ → Space p.d → Space p.d) (idx : ℤ × Space p.d → Fin p.d → ℤ) (mesh : ℤ → ℝ)
    (hWorkC7o : ∀ ω z j, Work ω z j → t18WorkC7o p D E c aH aO K Θ Cga M₀ ω (gOf j z) j)
    (hWorkSite : ∀ ω z j, Work ω z j → gOf j z = gridPoint (mesh (j + 1)) (idx (j, gOf j z)))
    (hfac : ∀ ω z j, Work ω z j → Work ω (gOf j z) j)
    (hnear : ∀ z j, cubicalRadius (z - gOf j z) ≤ (64 : ℝ) ^ j / 2)
    (hWork : ∀ ω, T18PDc3aWorkCrossing (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω)
      (Work ω) gOf aH)
    (hgridD : ∀ ε R e ω (g : Space p.d) (j : ℤ) (kk : ℕ), ε ∈ Ioo 0 εMax₀ → 0 < R →
      j ∈ scaleWin ε R ∩ G → j + 1 ∈ scaleWin ε R →
      9 * R / 8 ≤ cubicalRadius g → cubicalRadius g ≤ 15 * R / 8 → Work ω g j →
      g = gridPoint (mesh (j + 1)) (idx (j, g)) →
      R / 16 < cubicalRadius (pt₁ R e.1 - g) → R / 16 < cubicalRadius (pt₂ R e.2 - g) →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ grid ε R e (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, g))) (profL (g, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)))
    -- the realization facts off `Ex`
    (hExF : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ Ex ε R →
      (∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 → cubicalRadius c' = 13 * R / 8 →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 ω) ≤ (D ω).toExtMetric (a, c')) ∧
      (∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
        n₁ ≤ ((Finset.range N₁).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
          (cappedConstraint (0 : Space p.d) R) Cw bw (r₁ * R) w kk).card ∧
        n₂ ε ≤ ((Finset.range (N₂ ε)).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
          (cappedConstraint (0 : Space p.d) R) Cw bw (r₁ * R) w kk).card ∧
        n ε ≤ ((Finset.range (N ε)).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
          (cappedConstraint (0 : Space p.d) R) Cw bw (r₁ * R) w kk).card) ∧
      ω ∉ o9pcEvent p D c εc AHc (c7Nν ε ν) 1 ε R ∧
      ω ∉ t18pdc3cLoEvent p c B₀ ε R ∧
      ω ∉ c7EscGEventB p D c ν θ₀ (2 * mE) ε R)
    (hdensG : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      S18ScaleDensityAt θ Gp ε R → T18PDbMarginalDenseAt G ε R)
    -- constants
    (hεMax : εMax₀ ≤ 1 / 64) (hεMax32 : εMax₀ ≤ (64 : ℝ) ^ (-(32 : ℝ)))
    (hCw : 0 ≤ Cw) (hbw : 1 < bw) (hr₁ : 0 < r₁) (hbr₁ : bw * r₁ ≤ 1 / 16) (hρ98 : ρ ≤ 9 / 8)
    (hρr : ρ ≤ r₁ / bw ^ N₁) (hocc : (Cw / (1 + Cw)) ^ n₁ * Lcap < ℓ / 4)
    (hLcapη : ∀ ε ∈ Ioo 0 εMax₀, AUp + 2 * s18RecEta B₀ C ε ≤ Lcap)
    (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (haH : 0 < aH) (hAUp : 0 < AUp) (hℓ : 0 < ℓ)
    (hv₀ : v₀ ≤ ℓ / (12 * AUp * t18pdc3cCB (Fintype.card (Fin p.d → ZMod M)) J B₀))
    (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j) (ha : 0 < a)
    (hwinr : ∀ ε ∈ Ioo 0 εMax₀, 2 * ε ≤ r₁ / bw ^ N₂ ε)
    (hwin : ∀ ε ∈ Ioo 0 εMax₀, (Cw / (1 + Cw)) ^ n₂ ε * Lcap ≤ aH * ε ^ θ₀)
    (hsmallk : ∀ ε ∈ Ioo 0 εMax₀, 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : ∀ ε ∈ Ioo 0 εMax₀, (2 * ((Cw / (1 + Cw)) ^ n₂ ε * Lcap) / a *
      ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallNm : ∀ ε ∈ Ioo 0 εMax₀, (2 * ((Cw / (1 + Cw)) ^ n ε * Lcap) / a *
      ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : ∀ ε ∈ Ioo 0 εMax₀, 2 * ε ≤ C * (a / 2) / 4)
    (hsmallθ : ∀ ε ∈ Ioo 0 εMax₀, a / 2 * k * ε ^ θ₀ ≤ ℓ)
    (hmE : 0 ≤ mE) (hν0 : 0 ≤ ν) (hgap : ∀ ε ∈ Ioo 0 εMax₀, 3 ≤ (1 - ν) * Real.logb 64 ε⁻¹)
    (hCga : 0 ≤ Cga) (hAHo : 0 ≤ AHo) (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm)
    (hβ : K.βm ≤ t18o17β Cga)
    -- the builder and the span event
    (hbuild : T18PDc3cCoreBuilderFieldC7H p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J
      θ₀ f U F σ r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K ν
      (t18PremC7pcV p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp
        Cw bw r₁ n N profL v₀ wm a))
    (hspanE : T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀
      F σ θ εMax₀ Θ Work G Lcap ρ Ex K ν
      (t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp
        Cw bw r₁ n N profL v₀ wm a)) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ Gp ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
        (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
        (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
      ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
      ω ∈ s18GoodSet p D E C →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
          (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
        ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
      ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
          (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
        (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
          (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
          ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
      ∃ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
      ∃ Lc : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
          (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
        Lc.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (Lc.S0.card : ℝ) * assemblyQ b
        ∧ (∀ i ∈ Lc.S0, Lc.z i = t18c4zR i ∧ Lc.rad i = t18c4radR i / 2)
        ∧ (Lc.gm = 4 ∧ Lc.wm = 2 * K.wm)
        ∧ (∀ i ∈ Lc.S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i)
        ∧ aD ≤ Lc.a
        ∧ (2 + Lc.gm) * Lc.radM ≤ Lc.Hsep
        ∧ (∀ Z, S18AllowedSubset Lc.S0 (s18Forbidden Lc.S0 Lc.z Lc.Hsep) Z →
            ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R t18c4zR t18c4radR K.Λ' (assemblyQ b)
              (fun i => (t18c4Θ Θ i).base.W)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm
  set Kc := cappedConstraint (0 : Space p.d) R with hKdef
  set x : Kc := ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ with hxdef
  set y : Kc := ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ with hydef
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := hε.2.trans_le hεMax
  have hε8 : ε ≤ 1 / 8 := by linarith
  have hε16 : ε ≤ 1 / 16 := by linarith
  have hε32 : 32 * ε ≤ 1 := by linarith
  have hεe : ε < Real.exp (-1) := t18c4_lt_exp_neg_one hε64
  have hbad : ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R :=
    fun h => hbadEx (Or.inl h)
  have hEx : ω ∉ Ex ε R := fun h => hbadEx (Or.inr h)
  obtain ⟨hmac, hshells, hO9, hLo, hEsc⟩ := hExF ε hε R hR ω hEx
  obtain ⟨hhalfOf, hspan⟩ := t18pdb_not_badL_gen hbad
  have hS : 0 < i11RawUnit p c R 0 ω := mul_pos (hcpos R hR) (Real.exp_pos _)
  have hW32 : 32 ≤ (scaleWin ε R).ncard := by
    have hεN : ε < (64 : ℝ) ^ (-((31 : ℝ) + 1)) := by
      refine hε.2.trans_le (hεMax32.trans_eq ?_)
      norm_num
    have h31 := scaleWin_long (N := 31) hε0 hε64 hR hεN
    have : 31 < (scaleWin ε R).ncard := by exact_mod_cast h31
    omega
  have hdens' : T18PDbMarginalDenseAt G ε R := hdensG ε hε R hR hdens
  -- the common path
  have hx0 : cubicalRadius (x : Space p.d) ≤ 5 * R / 4 := hband₁ R hR e.1
  have hyL : 7 * R / 4 ≤ cubicalRadius (y : Space p.d) := hband₂ R hR e.2
  have hxy : (x : Space p.d) ≠ y := by
    intro hxy'
    rw [hxy'] at hx0
    linarith
  have hfin : (D ω).toExtMetric.internal Kc (x, y) < ⊤ := lt_of_le_of_lt hcap ENNReal.ofReal_lt_top
  have hSelRel := fun g => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g
  obtain ⟨Q, hQP, hgeo, hunit, hcont, hQ0, hQL, hL⟩ :=
    t18c4_commonPath_geodesic p D (Sel R e) x y hxy hSelRel hgood.1.1 hfin
  set L := s18CommonLength D Kc x y ω with hLdef
  have hcapR : L ≤ Lcap * i11RawUnit p c R 0 ω := by
    have h1 : L ≤ (AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω := by
      rw [hLdef, s18CommonLength]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (by have := le_max_right (ε ^ (B₀ + 1) / (8 * C)) 0
                        unfold s18RecEta; linarith) hS.le) hcap
    exact h1.trans (mul_le_mul_of_nonneg_right (hLcapη ε hε) hS.le)
  have hchainPt := o9pc_hchainPt D c εc AHc (c7Nν ε ν) hε0 hε16 hR ω hO9 (Work ω) gOf
    (fun z j _ => hnear z j)
  -- D3a's label geometry with the environment, at the deep depth
  obtain ⟨u, v, hu0, huv, hvL, hℓuv, hbandUV, hlabels⟩ :=
    o16c7_labelGeometryEnvV (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) (Work ω) gOf G
      (fun g J => o9pcLabelEnv p D c εc AHc (c7Nν ε ν) ε R ω g J) (aH := aH) (AH := AUp)
      (N₁ := N₁) (n₁ := n₁) (N₂ := N₂ ε) (n₂ := n₂ ε) hR hε0 hε8 hS hCw hbw
      (mul_pos hr₁ hR) (by nlinarith) hρ98
      (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hρr hR.le) hocc hW32 Q hgeo
      hunit hcont (by rw [hQ0]; exact hx0) (by rw [hQL]; exact hyL) hcapR hdens' (hhalfOf hdens')
      hspan hchainPt (hWork ω) hmac (fun w h1 h2 => (hshells w h1 h2).1)
      (fun w h1 h2 => (hshells w h1 h2).2.1)
  have hlen : ∀ a ∈ Icc 0 L, ∀ c' ∈ Icc 0 L, a ≤ c' →
      (D ω).toExtMetric ((Q a : Space p.d), (Q c' : Space p.d)) ≤ ENNReal.ofReal (c' - a) := by
    intro a ha c' hc' hac
    calc (D ω).toExtMetric ((fun τ => (Q τ : Space p.d)) a, (fun τ => (Q τ : Space p.d)) c')
        ≤ (D ω).toExtMetric.len (fun τ => (Q τ : Space p.d)) a c' :=
          ExtMetric.le_len (D ω).toExtMetric (fun τ => (Q τ : Space p.d)) hac
      _ = ENNReal.ofReal (c' - a) := S15.len_eq_of_hasUnitSpeedOn hunit ha.1 hac hc'.2
  have hgrid' : ∀ t j g kk, T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω)
      (Work ω) gOf G aH AUp ε R Cw bw (r₁ * R) (N₂ ε) (n₂ ε)
      (fun τ => (Q τ : Space p.d)) L u v t j g →
      9 * R / 8 ≤ cubicalRadius g → cubicalRadius g ≤ 15 * R / 8 →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ grid ε R e (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, g))) (profL (g, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)) := by
    intro t j g kk hG hb1 hb2 hc hmin
    obtain ⟨⟨hjG, hj1, z, hz, hzg⟩, -, -, -, h0, hLc, -, -, -⟩ := hG
    have hWg : Work ω g j := by rw [← hzg]; exact hfac ω z j hz
    have hsg : g = gridPoint (mesh (j + 1)) (idx (j, g)) := by
      have := hWorkSite ω z j hz
      rw [hzg] at this
      exact this
    have h0' : R / 16 < cubicalRadius ((Q 0 : Space p.d) - g) := h0
    have hL' : R / 16 < cubicalRadius ((Q L : Space p.d) - g) := hLc
    rw [hQ0] at h0'
    rw [hQL] at hL'
    exact hgridD ε R e ω g j kk hε hR hjG hj1 hb1 hb2 hWg hsg h0' hL' hc hmin
  -- the premise producer
  obtain ⟨b, hb, S0, hprem, hV⟩ :=
    c7r4_premC7pc_of_labelsG p D E ω hgood.1.1 c hc0 R k Θ aH aO K Cga M₀ εc AHc AHo
      ν mE θ₀ (Work ω) gOf G (AH := AUp) (Nm := N ε) (nm := n ε) (N₂ := N₂ ε) (n₂ := n₂ ε) Q hgeo
      hunit hcont M J (grid ε R e) profL idx mesh (B₀ := B₀) (ℓ₀ := ℓ) (v₀ := v₀) (Lcap := Lcap)
      (wm := wm) (a := a) (Ccmp := C) (Lc := L)
      (hWorkC7o ω) (hWorkSite ω) (hfac ω) hnear hu0 huv hvL hbandUV hlabels hlen hLo hgrid' hbw
      (mul_pos hr₁ hR) (by nlinarith) (fun w h1 h2 => (hshells w h1 h2).2.2) hB₀ hθ₀ hε0 hεe hε32
      hR haH hCw hcapR
      (by
        rw [mul_div_right_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hwinr ε hε) hR.le)
      (hwin ε hε) hAUp hS hℓ hℓuv hv₀ hmesh hsep ha (hℓuv.trans (by linarith))
      (hsmallk ε hε) (hsmallN ε hε) (hsmallNm ε hε) (hsmallE ε hε) (hsmallθ ε hε)
      hEsc hmE hν0 (hgap ε hε) hCga hAHo hHm hβ
  -- to the record's common path
  have hQeq : (fun τ => (Q τ : Space p.d)) = s18CommonUnitPath D (Sel R e) Kc x y ω := funext hQP
  have hband' : ∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) Kc x y ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) Kc x y ω τ) ≤ 13 * R / 8 := by
    intro τ hτ
    rw [← hQP τ]
    exact hbandUV τ hτ
  have hprem' := hprem
  obtain ⟨hsub, hcount, -, -, -, -, -, -, hcertS, -⟩ := hprem
  rw [hQeq] at hprem'
  have hV' := hV
  rw [hQeq] at hV'
  have hpc : t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G
      AUp Cw bw r₁ n N profL v₀ wm a Sel ε R hR e ω u v b S0 := hprem'
  have hpcV : t18PremC7pcV p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work
      G AUp Cw bw r₁ n N profL v₀ wm a Sel ε R hR e ω u v b S0 := ⟨hpc, hV'⟩
  obtain ⟨Lc', hS0eq, hzr, hgmwm, haD, hHsep, hHval⟩ :=
    hbuild Sel hSel ε hε R hR (t18pda_scaleDensityAt_mono hGp hdens) ω hω hbadEx hgood e he hcap hnm u v hu0 huv hvL hband' b hb S0
      hpcV
  have hspanS := hspanE Sel hSel ε hε R hR (t18pda_scaleDensityAt_mono hGp hdens) ω hω hbadEx hgood e he hcap hnm u v hu0 huv hvL
    hband' b hb S0 hpc
  have hallowed := o16c7_allowed_of_o11 (S0 := S0) (zc := Lc'.z) (Hc := Lc'.Hsep)
    (fun Z => ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z) Kc x y c R t18c4zR t18c4radR
      K.Λ' (assemblyQ b) (fun i => (t18c4Θ Θ i).base.W)) hspanS hHval.symm.le
    (fun i hi => (hzr i hi).1)
  refine ⟨b, hb, Lc', hS0eq ▸ hsub, hS0eq ▸ hcount, fun i hi => hzr i (hS0eq ▸ hi), hgmwm,
    fun i hi => hcertS i (hS0eq ▸ hi), haD, hHsep, ?_⟩
  rw [hS0eq]
  exact hallowed

/-! ## §18. C7d's exceptional event: seven members (the meso shell family added) -/

/-- **C7d's `Ex`** (F1's repair needs three shell depths): `c7r4Ex` (macro, the shells at `(N₁, N₂)`,
O9-ν's chain, the unit floor, O9-PC, EscG) and the shell family at the meso depth `(Nm, Nm)`. -/
def c7r4ExD (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ nm Nm : ℕ)
    (εc AHν AHpc : ℝ) (N : ℕ) (B₀ ν θ₀ mE ε R : ℝ) : Set (Distribution p.d) :=
  c7r4Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ν θ₀ mE ε R ∪
    t18ExShellL p D C b r₀ lam nm nm Nm Nm R

/-- Untouched good shells are D3a's good shells: the counts compare. -/
theorem c7r4_card_sd_le {d : ℕ} {A : ExtMetric (Space d)} {K : Set (Space d)} {C b r₀ lam : ℝ}
    {w : Space d} (N : ℕ) :
    ((Finset.range N).filter fun k => t18sdShellGood A K C b r₀ lam w k).card ≤
      ((Finset.range N).filter fun k => t18pdc3aShellGood A K C b r₀ w k).card :=
  Finset.card_le_card (fun k hk => by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, t18sdShellGood_pdc3a hk.2⟩)

/-- **The realization facts off C7d's `Ex`** (`c7r4_hlabCR_of_parts`'s `hExF`): the macro crossing,
the three shell counts in D3a's form, O9-PC's per-centre event, the unit floor and the EscG event. -/
theorem c7r4ExD_facts {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ℓ C b r₀ lam : ℝ}
    {n₁ n₂ N₁ N₂ nm Nm : ℕ} {εc AHν AHpc : ℝ} {N : ℕ} {B₀ ν θ₀ mE ε R : ℝ} {ω : Distribution p.d}
    (h : ω ∉ c7r4ExD p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ nm Nm εc AHν AHpc N B₀ ν θ₀ mE ε R) :
    (∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 → cubicalRadius c' = 13 * R / 8 →
      ENNReal.ofReal (ℓ * i11RawUnit p c R 0 ω) ≤ (D ω).toExtMetric (a, c')) ∧
    (∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
        (cappedConstraint (0 : Space p.d) R) C b r₀ w kk).card ∧
      n₂ ≤ ((Finset.range N₂).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
        (cappedConstraint (0 : Space p.d) R) C b r₀ w kk).card ∧
      nm ≤ ((Finset.range Nm).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
        (cappedConstraint (0 : Space p.d) R) C b r₀ w kk).card) ∧
    ω ∉ o9pcEvent p D c εc AHpc N 1 ε R ∧
    ω ∉ t18pdc3cLoEvent p c B₀ ε R ∧
    ω ∉ c7EscGEventB p D c ν θ₀ (2 * mE) ε R := by
  have hmac : ∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 → cubicalRadius c' = 13 * R / 8 →
      ENNReal.ofReal (ℓ * i11RawUnit p c R 0 ω) ≤ (D ω).toExtMetric (a, c') := by
    by_contra hc
    exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))))
  have hsh : ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun kk => t18sdShellGood (D ω).toExtMetric
        (cappedConstraint 0 R) C b r₀ lam w kk).card ∧
      n₂ ≤ ((Finset.range N₂).filter fun kk => t18sdShellGood (D ω).toExtMetric
        (cappedConstraint 0 R) C b r₀ lam w kk).card := by
    by_contra hc
    exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
  have hshm : ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      nm ≤ ((Finset.range Nm).filter fun kk => t18sdShellGood (D ω).toExtMetric
        (cappedConstraint 0 R) C b r₀ lam w kk).card ∧
      nm ≤ ((Finset.range Nm).filter fun kk => t18sdShellGood (D ω).toExtMetric
        (cappedConstraint 0 R) C b r₀ lam w kk).card := by
    by_contra hc
    exact h (Or.inr hc)
  refine ⟨hmac, fun w h1 h2 => ⟨(hsh w h1 h2).1.trans (c7r4_card_sd_le N₁),
    (hsh w h1 h2).2.trans (c7r4_card_sd_le N₂), (hshm w h1 h2).1.trans (c7r4_card_sd_le Nm)⟩,
    fun hc => h (Or.inl (Or.inl (Or.inr hc))), fun hc => h (Or.inl (Or.inl (Or.inl (Or.inr hc)))),
    fun hc => h (Or.inl (Or.inr hc))⟩

/-- **C7d's `hEx` budget**: the seven members at `pUp/336` give `pUp/48` (`c7r4_r3share` and
`c7r4Ex_real_le` at `6·pUp/7`, the meso shell family at `pUp/336`). -/
theorem c7r4ExD_real_le (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ)
    (n₁ n₂ N₁ N₂ nm Nm : ℕ) (εc AHν AHpc : ℝ) (N : ℕ) (B₀ ν θ₀ mE ε R pUp : ℝ)
    (hMac : (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 336)
    (hShell : (i11Law p).real (t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R) ≤ pUp / 336)
    (hChain : (i11Law p).real (t18ExChainD p D c εc AHν N ε R) ≤ pUp / 336)
    (hLo : (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) ≤ pUp / 336)
    (hPC : (i11Law p).real (o9pcEvent p D c εc AHpc N 1 ε R) ≤ pUp / 336)
    (hG : (i11Law p).real (c7EscGEventB p D c ν θ₀ (2 * mE) ε R) ≤ pUp / 336)
    (hShm : (i11Law p).real (t18ExShellL p D C b r₀ lam nm nm Nm Nm R) ≤ pUp / 336) :
    (i11Law p).real
      (c7r4ExD p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ nm Nm εc AHν AHpc N B₀ ν θ₀ mE ε R) ≤ pUp / 48 := by
  have e : pUp / 336 = 6 * pUp / 7 / 288 := by ring
  rw [e] at hMac hShell hChain hLo hPC hG
  have h3 := c7r4_r3share p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R (6 * pUp / 7) hMac
    hShell hChain hLo hPC
  have h6 := c7r4Ex_real_le p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ν θ₀ mE ε R
    (6 * pUp / 7) h3 hG
  calc (i11Law p).real
        (c7r4ExD p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ nm Nm εc AHν AHpc N B₀ ν θ₀ mE ε R)
      ≤ (i11Law p).real (c7r4Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ν θ₀ mE ε R) +
          (i11Law p).real (t18ExShellL p D C b r₀ lam nm nm Nm Nm R) := measureReal_union_le _ _
    _ ≤ pUp / 48 := by linarith

/-- **`hdensG` when every window level is good** (uniform per-label marginals, as the six-part budget
gives at every level): the good levels are dense in any nonempty window. -/
theorem c7r4_dense_of_forall {G : Set ℤ} {ε R : ℝ} (hG : ∀ j ∈ scaleWin ε R, j ∈ G)
    (hW : 1 ≤ (scaleWin ε R).ncard) : T18PDbMarginalDenseAt G ε R := by
  unfold T18PDbMarginalDenseAt
  rw [Set.inter_eq_left.mpr hG]
  have : (1 : ℝ) ≤ (scaleWin ε R).ncard := by exact_mod_cast hW
  linarith

/-- **Every level is good for the relocated extended predicate** once the six parts fail with
probability `≤ q₀/6` at every centre and level (`c7r4_goodLevelX`, `c7r4_goodLevel_relocate`). -/
theorem c7r4_allGood_XL (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (h6 : ∀ (j : ℤ) (z : Space p.d),
      i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal (q₀ / 6) ∧
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal (q₀ / 6)) (j : ℤ) :
    j ∈ t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7xL p D E c aH aO K Θ Cga M₀ lat h z j) :=
  c7r4_goodLevel_relocate p lat (c7r4_goodLevelX p D E c aH aO K Θ Cga M₀ hq₀ j (h6 j))

/-! ## §19. P3: the record's grid (ω-independent: the bin's unit index is not used)

The bin key `t18pdc3cKey ε R S (j+1) col prof s` depends on the realization only through its last
component, the dyadic unit index. The grid below ignores that component: the grid of a bin
`(n, col, pr, ·)` is the set of colour-`col` lattice sites of level `j = c7r4LevOf ε R n` in the band
`9R/8 ≤ ρ ≤ 15R/8`, with template index `pr` (O1C7F's period `J`: the least certified index is
`< J`). Then `hgrid` is a lattice count, `hsep` is the colour separation, and `hvanR` holds because
the band keeps every bump off the macro sphere. -/

/-- The level of radius index `n` (the inverse of `t18pdc3cRadIdx ε R (j + 1)` on the window). -/
def c7r4LevOf (ε R : ℝ) (n : ℕ) : ℤ := (n : ℤ) + ⌈Real.logb 64 (ε ^ 2 * R)⌉ - 1

theorem c7r4LevOf_radIdx {ε R : ℝ} {j : ℤ} (hj : j + 1 ∈ scaleWin ε R) (hεR : 0 < ε ^ 2 * R) :
    c7r4LevOf ε R (t18pdc3cRadIdx ε R (j + 1)) = j := by
  have h1 : ⌈Real.logb 64 (ε ^ 2 * R)⌉ ≤ j + 1 := by
    rw [Int.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hεR, Real.rpow_intCast]
    exact hj.1
  unfold c7r4LevOf t18pdc3cRadIdx
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- `64^j ≥ ε²R/64` at the level of every radius index. -/
theorem c7r4LevOf_lower {ε R : ℝ} (hεR : 0 < ε ^ 2 * R) (n : ℕ) :
    ε ^ 2 * R / 64 ≤ (64 : ℝ) ^ c7r4LevOf ε R n := by
  have h1 : Real.logb 64 (ε ^ 2 * R) - 1 ≤ ((c7r4LevOf ε R n : ℤ) : ℝ) := by
    unfold c7r4LevOf
    push_cast
    have := Int.le_ceil (Real.logb 64 (ε ^ 2 * R))
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : (64 : ℝ) ^ (Real.logb 64 (ε ^ 2 * R) - 1) ≤ (64 : ℝ) ^ ((c7r4LevOf ε R n : ℤ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_intCast, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    hεR, Real.rpow_one] at h2
  exact h2

/-- The template index as the bin's profile component (O1C7F's period `J`). -/
def c7r4Prof (J : ℕ) [NeZero J] {d : ℕ} (i : T18C4Lab d) : Fin J :=
  ⟨i.2.2 % J, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne J))⟩

open Classical in
/-- **The record's grid** (for the menu pair `(x, y)`): the colour-`col` lattice sites of level
`j = c7r4LevOf ε R n` in the band `9R/8 ≤ ρ ≤ 15R/8`, at template index `pr`, at distance `> R/16`
from both menu points, provided the level is small (`Csm·64^{j+1} ≤ R`) and in the window
(`64^{j+1} ≤ εR`). -/
def c7r4Grid (d M J : ℕ) [NeZero M] (mesh : ℤ → ℝ) (Csm : ℝ) (x y : Space d) (ε R : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ) : Finset (T18C4Lab d) :=
  ((gridIndex d (⌈2 * R / mesh (c7r4LevOf ε R b.1 + 1)⌉₊ + 1)).filter (fun k =>
      t18pdc3cColor M k = b.2.1 ∧
      9 * R / 8 ≤ cubicalRadius (gridPoint (mesh (c7r4LevOf ε R b.1 + 1)) k) ∧
      cubicalRadius (gridPoint (mesh (c7r4LevOf ε R b.1 + 1)) k) ≤ 15 * R / 8 ∧
      Csm * (64 : ℝ) ^ (c7r4LevOf ε R b.1 + 1) ≤ R ∧ (64 : ℝ) ^ (c7r4LevOf ε R b.1 + 1) ≤ ε * R ∧
      R / 16 < cubicalRadius (x - gridPoint (mesh (c7r4LevOf ε R b.1 + 1)) k) ∧
      R / 16 < cubicalRadius (y - gridPoint (mesh (c7r4LevOf ε R b.1 + 1)) k))).image
    (fun k => (gridPoint (mesh (c7r4LevOf ε R b.1 + 1)) k, c7r4LevOf ε R b.1, (b.2.2.1 : ℕ)))

/-- The least certified template index is below O1C7F's period. -/
theorem c7r4_kk_lt_of_period {p : Parameters} (D E : Rule p)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) {J : ℕ} (hJ : 0 < J)
    (hper : ∀ z j k, Θ z j k = Θ z j (k % J)) {ω : Distribution p.d} {g : Space p.d} {j : ℤ}
    {kk : ℕ} (hc : ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk))
    (hmin : ∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) : kk < J := by
  by_contra h
  have hlt : kk % J < kk := lt_of_lt_of_le (Nat.mod_lt _ hJ) (not_lt.mp h)
  apply hmin (kk % J) hlt
  have he : t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) ((g, j, kk % J) : T18C4Lab p.d) =
      t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) ((g, j, kk) : T18C4Lab p.d) := by
    simp only [t18Cert, t18c4Θ, t18c4zR, t18c4radR]
    rw [← hper g (j + 1) kk]
  rw [he]
  exact hc

/-- **Grid membership of a selected label** (the record's design side of `hgridD`). -/
theorem c7r4Grid_mem {d M J : ℕ} [NeZero M] [NeZero J] {mesh : ℤ → ℝ} (hm : ∀ j, 0 < mesh j)
    {Csm : ℝ} {x y : Space d}
    {ε R : ℝ} (hε : 0 < ε) (hεC : Csm * ε ≤ 1) (hR : 0 < R) {g : Space d} {j : ℤ} {kk : ℕ}
    (hj1 : j + 1 ∈ scaleWin ε R) (hb1 : 9 * R / 8 ≤ cubicalRadius g)
    (hb2 : cubicalRadius g ≤ 15 * R / 8)
    (hsite : g = gridPoint (mesh (j + 1)) (c7r4Idx mesh (j, g)))
    (hx : R / 16 < cubicalRadius (x - g)) (hy : R / 16 < cubicalRadius (y - g)) (hkk : kk < J)
    (S s : ℝ) :
    ((g, j, kk) : T18C4Lab d) ∈ c7r4Grid d M J mesh Csm x y ε R
      (t18pdc3cKey ε R S (j + 1) (t18pdc3cColor M (c7r4Idx mesh (j, g))) (c7r4Prof J (g, j, kk)) s) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = c7r4Idx mesh (j, g) := ⟨_, rfl⟩
  rw [← hk] at hsite ⊢
  have hεR : 0 < ε ^ 2 * R := by positivity
  have hlev : c7r4LevOf ε R (t18pdc3cRadIdx ε R (j + 1)) = j := c7r4LevOf_radIdx hj1 hεR
  unfold c7r4Grid t18pdc3cKey
  simp only [hlev]
  rw [Finset.mem_image]
  refine ⟨k, Finset.mem_filter.mpr ⟨?_, rfl, by rw [← hsite]; exact hb1, by rw [← hsite]; exact hb2,
    ?_, hj1.2, by rw [← hsite]; exact hx, by rw [← hsite]; exact hy⟩, ?_⟩
  · -- the index box
    rw [gridIndex, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hmj := hm (j + 1)
    have hgi : |(g : Space d) i| ≤ 2 * R := by
      have := norm_le_pi_norm (fun i' : Fin d => (g : Space d) i') i
      rw [Real.norm_eq_abs] at this
      have h' : cubicalRadius g = ‖fun i' : Fin d => (g : Space d) i'‖ := rfl
      linarith
    have hgk : (g : Space d) i = (k i : ℝ) * mesh (j + 1) := by
      rw [hsite]; rfl
    rw [hgk, abs_mul, abs_of_pos hmj] at hgi
    have hki : |(k i : ℝ)| ≤ 2 * R / mesh (j + 1) := by rw [le_div_iff₀ hmj]; exact hgi
    have hc : 2 * R / mesh (j + 1) ≤ (⌈2 * R / mesh (j + 1)⌉₊ : ℝ) := Nat.le_ceil _
    rw [abs_le] at hki
    constructor
    · have : (-(((⌈2 * R / mesh (j + 1)⌉₊ + 1 : ℕ) : ℤ) : ℝ)) ≤ (k i : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · have : (k i : ℝ) ≤ (((⌈2 * R / mesh (j + 1)⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  · -- the level is small
    by_cases hC : Csm ≤ 0
    · have : 0 < (64 : ℝ) ^ (j + 1) := zpow_pos (by norm_num) _
      nlinarith
    · have h1 : (64 : ℝ) ^ (j + 1) ≤ ε * R := hj1.2
      have h2 : Csm * (64 : ℝ) ^ (j + 1) ≤ Csm * (ε * R) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (not_le.mp hC))
      have h3 : Csm * ε * R ≤ 1 * R := mul_le_mul_of_nonneg_right hεC hR.le
      linarith
  · -- the label
    simp only [c7r4Prof, Nat.mod_eq_of_lt hkk]
    rw [← hsite]

/-- **The grid count** (`hgrid`): at mesh `c7r4Mesh d δ`, every bin's grid has at most
`(128√d/δ + 5)^d ε^{-2d}` labels. -/
theorem c7r4Grid_card {d M J : ℕ} [NeZero M] {δ : ℝ} (hδ : 0 < δ) {ε R : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hR : 0 < R) (hd : 1 ≤ d)
    (b : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ)
    (Csm : ℝ) (x y : Space d) :
    ((c7r4Grid d M J (c7r4Mesh d δ) Csm x y ε R b).card : ℝ) ≤
      (128 * Real.sqrt d / δ + 5) ^ d * ε ^ (-2 * (d : ℝ)) := by
  classical
  set j := c7r4LevOf ε R b.1 with hj
  have hεR : 0 < ε ^ 2 * R := by positivity
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h64 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hlow : ε ^ 2 * R / 64 ≤ (64 : ℝ) ^ j := c7r4LevOf_lower hεR b.1
  have hmesh : c7r4Mesh d δ (j + 1) = 2 * δ * (64 : ℝ) ^ j / Real.sqrt d := by
    unfold c7r4Mesh; rw [add_sub_cancel_right]
  have hmpos : 0 < c7r4Mesh d δ (j + 1) := by rw [hmesh]; positivity
  -- `2R/mesh ≤ 64√d/(δε²)`
  have hratio : 2 * R / c7r4Mesh d δ (j + 1) ≤ 64 * Real.sqrt d / δ * (ε ^ 2)⁻¹ := by
    rw [hmesh, div_le_iff₀ (by positivity)]
    have hε2 : 0 < ε ^ 2 := by positivity
    have e1 : 64 * Real.sqrt d / δ * (ε ^ 2)⁻¹ * (2 * δ * (64 : ℝ) ^ j / Real.sqrt d) =
        128 * (64 : ℝ) ^ j / ε ^ 2 := by
      field_simp
      norm_num
    rw [e1, le_div_iff₀ hε2]
    nlinarith
  set N := ⌈2 * R / c7r4Mesh d δ (j + 1)⌉₊ + 1 with hN
  have hNle : 2 * (N : ℝ) + 1 ≤ (128 * Real.sqrt d / δ + 5) * (ε ^ 2)⁻¹ := by
    have h1 : (⌈2 * R / c7r4Mesh d δ (j + 1)⌉₊ : ℝ) < 2 * R / c7r4Mesh d δ (j + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hinv : 1 ≤ (ε ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (by nlinarith)
    have e2 : (128 * Real.sqrt d / δ + 5) * (ε ^ 2)⁻¹ =
        2 * (64 * Real.sqrt d / δ * (ε ^ 2)⁻¹) + 5 * (ε ^ 2)⁻¹ := by ring
    rw [hN]; push_cast
    linarith
  have hcard : ((c7r4Grid d M J (c7r4Mesh d δ) Csm x y ε R b).card : ℝ) ≤
      ((gridIndex d N).card : ℝ) := by
    unfold c7r4Grid
    exact_mod_cast (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  rw [gridIndex_card] at hcard
  refine hcard.trans ?_
  calc (2 * (N : ℝ) + 1) ^ d ≤ ((128 * Real.sqrt d / δ + 5) * (ε ^ 2)⁻¹) ^ d :=
        pow_le_pow_left₀ (by positivity) hNle d
    _ = (128 * Real.sqrt d / δ + 5) ^ d * ε ^ (-2 * (d : ℝ)) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ε 2, ← Real.rpow_neg_one, ← Real.rpow_mul hε.le,
          ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring

/-- **The colour separation** (`hsep`): two distinct labels of one bin are `wm`-separated. -/
theorem c7r4Grid_sep {d M J : ℕ} [NeZero M] {mesh : ℤ → ℝ} (hm : ∀ j, 0 < mesh j) {wm : ℝ}
    (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j) (Csm : ℝ) (x y : Space d) (ε R : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ) :
    ∀ i ∈ c7r4Grid d M J mesh Csm x y ε R b, ∀ i' ∈ c7r4Grid d M J mesh Csm x y ε R b, i ≠ i' →
      wm * (t18c4radR i + t18c4radR i') < cubicalRadius (t18c4zR i - t18c4zR i') := by
  classical
  intro i hi i' hi' hne
  unfold c7r4Grid at hi hi'
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hi'
  have hkk : k ≠ k' := fun h => hne (by rw [h])
  have hcol : t18pdc3cColor M k = t18pdc3cColor M k' :=
    (Finset.mem_filter.mp hk).2.1.trans (Finset.mem_filter.mp hk').2.1.symm
  have h1 := t18pdc3c_color_sep (hm (c7r4LevOf ε R b.1 + 1)) hcol hkk
  have h2 := hsep (c7r4LevOf ε R b.1 + 1)
  simp only [t18c4radR, t18c4zR]
  linarith

/-- **The bumps vanish on the macro sphere** (`hvanR`): the band `ρ ≥ 9R/8` and the small level keep
every label's middle shell off `‖w‖ = R`. -/
theorem c7r4Grid_van {d M J : ℕ} [NeZero M] {mesh : ℤ → ℝ} (f : T18C4Lab d → Space d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆
      {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
        cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) {Csm : ℝ} (hCsm : 16 ≤ Csm)
    (x y : Space d) (ε R : ℝ) (b : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ) :
    ∀ i ∈ c7r4Grid d M J mesh Csm x y ε R b, ∀ u : Space d, ‖u‖ = 1 →
      f i ((0 : Space d) + R • u) = 0 := by
  classical
  intro i hi u hu
  unfold c7r4Grid at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨-, -, hb1, -, hsmall', -, -, -⟩ := Finset.mem_filter.mp hk
  have hsmall : 16 * (64 : ℝ) ^ (c7r4LevOf ε R b.1 + 1) ≤ R := by
    have : 0 < (64 : ℝ) ^ (c7r4LevOf ε R b.1 + 1) := zpow_pos (by norm_num) _
    nlinarith
  set g := gridPoint (mesh (c7r4LevOf ε R b.1 + 1)) k with hg
  have h64 : 0 < (64 : ℝ) ^ (c7r4LevOf ε R b.1 + 1) := zpow_pos (by norm_num) _
  have hR : 0 < R := by linarith
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hw := hsuppA _ hmem
  simp only [mem_ofPred_eq, t18c4radR, t18c4zR] at hw
  have hwR : cubicalRadius ((0 : Space d) + R • u) ≤ R := by
    refine (cubicalRadius_le_norm _).trans ?_
    rw [zero_add, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have htri := cubicalRadius_sub_le g ((0 : Space d) + R • u) 0
  rw [sub_zero, sub_zero, cubicalRadius_sub_comm g] at htri
  linarith [hw.2]

/-- **The band facts of the grid** (`o14c7_holds`'s `hlo`, `hhi`, `hxfar`, `hyfar`): with
`Csm ≥ max(192, 2wm)` every grid label has `R/4 + wm r ≤ ρ(z) ≤ 4R − wm r` and `12 r` clearance from
both menu points. -/
theorem c7r4Grid_band {d M J : ℕ} [NeZero M] {mesh : ℤ → ℝ} {Csm wm : ℝ} (hwm : 0 ≤ wm)
    (hC192 : 192 ≤ Csm) (hCwm : 2 * wm ≤ Csm) (x y : Space d) (ε R : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ) :
    ∀ i ∈ c7r4Grid d M J mesh Csm x y ε R b,
      (R / 4 + wm * t18c4radR i ≤ cubicalRadius (t18c4zR i - 0)) ∧
      (cubicalRadius (t18c4zR i - 0) + wm * t18c4radR i ≤ 4 * R) ∧
      (12 * t18c4radR i ≤ cubicalRadius (x - t18c4zR i)) ∧
      (12 * t18c4radR i ≤ cubicalRadius (y - t18c4zR i)) := by
  classical
  intro i hi
  unfold c7r4Grid at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨-, -, hb1, hb2, hsmall, -, hx, hy⟩ := Finset.mem_filter.mp hk
  simp only [t18c4radR, t18c4zR, sub_zero]
  set r := (64 : ℝ) ^ (c7r4LevOf ε R b.1 + 1) with hr
  have hr0 : 0 < r := zpow_pos (by norm_num) _
  have hR : 0 < R := by nlinarith
  have h12 : 12 * r ≤ R / 16 := by nlinarith
  have hwr : wm * r ≤ R / 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The site hypothesis `hgridD` of `c7r4_hlabCR_of_parts` at the design** (F3's lattice, O1C7F's
period `J`): every selected label lies in the grid of its key. -/
theorem c7r4_hgridD_design (p : Parameters) (D E : Rule p) (M J : ℕ) [NeZero M] [NeZero J]
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hper : ∀ z j k, Θ z j k = Θ z j (k % J)) {mesh : ℤ → ℝ} (hm : ∀ j, 0 < mesh j) {Csm : ℝ}
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {εMax₀ : ℝ}
    (hεC : ∀ ε ∈ Ioo 0 εMax₀, Csm * ε ≤ 1) :
    ∀ ε R (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) ω (g : Space p.d) (j : ℤ) (kk : ℕ),
      ε ∈ Ioo 0 εMax₀ → 0 < R →
      j ∈ scaleWin ε R ∩ G → j + 1 ∈ scaleWin ε R →
      9 * R / 8 ≤ cubicalRadius g → cubicalRadius g ≤ 15 * R / 8 → Work ω g j →
      g = gridPoint (mesh (j + 1)) (c7r4Idx mesh (j, g)) →
      R / 16 < cubicalRadius (pt₁ R e.1 - g) → R / 16 < cubicalRadius (pt₂ R e.2 - g) →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ (fun ε R (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) =>
        c7r4Grid p.d M J mesh Csm (pt₁ R e.1) (pt₂ R e.2) ε R) ε R e
        (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
          (t18pdc3cColor M (c7r4Idx mesh (j, g))) (c7r4Prof J (g, j, kk))
          (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)) := by
  intro ε R e ω g j kk hε hR _ hj1 hb1 hb2 _ hsite hx hy hc hmin
  have hkk : kk < J := c7r4_kk_lt_of_period D E Θ (Nat.pos_of_ne_zero (NeZero.ne J)) hper hc hmin
  exact c7r4Grid_mem hm hε.1 (hεC ε hε) hR hj1 hb1 hb2 hsite hx hy hkk _ _

/-! ## §20. P4: the record's `hlabLCV` at the design grid (`o14c7_holds`) -/

open Classical in
/-- **P4: C7d's ledger clause `hlabLCV` at the design grid.** `o14c7_holds` with
`grid := c7r4Grid … (pt₁ R e.1) (pt₂ R e.2)` and `F := fun ε R e b _ Z => Fs ε R e b Z`; the grid's
separation, band, clearance and vanishing hypotheses are §19's lemmas (`c7r4Grid_sep`,
`c7r4Grid_band`, `c7r4Grid_van`), and the contract is taken in O1C7F's template form (`T18C7CtrR` at
`(fL, UL, c₁)`, rewritten to the arm data's own `f, U, c1`). Event 4 at C7 is the record's event 7
at `radX = 4·radR` (definitionally). -/
theorem c7r4_hlabLCV_design (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ) (M J : ℕ) [NeZero M] (θ₀ : ℝ) (mesh : ℤ → ℝ) (hm : ∀ j, 0 < mesh j) (Csm : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (Fs : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ)
    (c₁ bl Arest H₀ εMax₀ : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
    (UL : Space p.d → ℤ → ℕ → Set (Space p.d)) (aD : ℝ)
    (hgDae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D)
    (hgEae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E)
    (hfinae : ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤)
    (hcpos : ∀ R, 0 < R → 0 < c R) (hc : ∀ r, 0 ≤ c r)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁)
    (hfΘ : ∀ i w, (t18c4Θ Θ i).base.f w = f i w)
    (hsuppA : ∀ i, tsupport (f i) ⊆
      {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
        cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (hsep : ∀ j, 2 * K.wm * (64 : ℝ) ^ j < M * mesh j)
    (hC192 : 192 ≤ Csm) (hCwm : 2 * K.wm ≤ Csm)
    (hUsub : ∀ j, U j ⊆ s18CBall (t18c4zR j) (K.wm * t18c4radR j))
    (hFsum : ∀ ε R e b Z w, Fs ε R e b Z w = ∑ i ∈ Z, f i w)
    (hbA : ∀ b, bl * assemblyQ b ≤ bA b) (hArest : K.rG ≤ Arest)
    (hAUp : 0 < AUp) (haD : 0 < aD)
    (hH₀ : ∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂(i11Law p),
      let fam := ((c7r4Grid p.d M J mesh Csm (pt₁ R e.1) (pt₂ R e.2) ε R b).powersetCard m).filter
        (fun Z => addFun ω (Fs ε R e b Z) ∈
          i11FullOutputEvent7 p D E (Sel R e) f U Z (Fs ε R e b Z) (cappedConstraint 0 R)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
            ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) t18c4zR t18c4radR (fun i => 4 * t18c4radR i) aD
            (assemblyQ b) (t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ)) K.Λ'
            (fun i => (t18c4Θ Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (fun Z => Fs ε R e b Z) c) := by
  have hwm : 0 ≤ K.wm := le_trans (by norm_num) K.wm_ge
  have hΘb : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1 := by
    intro z J k
    have h := hΘ z J k
    rw [h.hf, h.hU, h.hc1]
    exact h
  have hband := fun (ε R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) b =>
    c7r4Grid_band (M := M) (J := J) (mesh := mesh) hwm hC192 hCwm (pt₁ R e.1) (pt₂ R e.2) ε R b
  intro Sel hSel ε hε R hR hdens e he b hb m hm'
  have H := o14c7_holds p D E c AUp ARev pRev pt₁ pt₂ Wm₁ Wm₂ C hpt₁ hpt₂ B₀
    (Fintype.card (Fin p.d → ZMod M)) J θ₀
    (fun ε R e => c7r4Grid p.d M J mesh Csm (pt₁ R e.1) (pt₂ R e.2) ε R) f U
    (fun ε R e b _ Z => Fs ε R e b Z) σ r k θ κ θb bA c₁ bl Arest H₀ εMax₀ K Θ aD hgDae hgEae
    hfinae hcpos hc hΘb hfΘ
    (fun ε R e b => c7r4Grid_sep hm hsep _ _ _ ε R b) hUsub
    (fun ε R e b i hi => (hband ε R e b i hi).1) (fun ε R e b i hi => (hband ε R e b i hi).2.1)
    (fun ε R e b i hi => (hband ε R e b i hi).2.2.1) (fun ε R e b i hi => (hband ε R e b i hi).2.2.2)
    (fun ε R e b => c7r4Grid_van f hsuppA (le_trans (by norm_num) hC192) _ _ ε R b)
    (fun ε R e b _ Z w => hFsum ε R e b Z w) hbA hArest hAUp haD hH₀
    Sel hSel ε hε R hR hdens e he b hb m hm'
  filter_upwards [H] with ω hω
  obtain ⟨L, -⟩ := hω
  exact ⟨L⟩

/-! ## §21. P2: the H-builder's template binders from O1C7F's contract -/

/-- **P2: the template binders** of `o16c7_o13c7bVH_holds` (and the record's template fields) at the
design `f i := (t18c4Θ Θ i).base.f`, `U i := (t18c4Θ Θ i).base.U`, from O1C7F's contract in its
template form (`T18C7CtrR … (fL z J k) (UL z J k) c₁`). The constants: `wm := K.wm`, `ρc := K.ρc = 2`,
`inactL := K.rI`, `ArestL := K.rG`, any `bl ≤ K.b'`, any `aH ≥ K.a'`. Not covered here: the uniform
sup bound `hfb` (finding F4) and the CM bound of the capped sum. -/
theorem c7r4_templateBinders (p : Parameters) (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
    (UL : Space p.d → ℤ → ℕ → Set (Space p.d)) (c₁ aH bl : ℝ)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁)
    (haH : K.a' ≤ aH) (hbl : bl ≤ K.b') :
    let f : T18C4Lab p.d → Space p.d → ℝ := fun i => (t18c4Θ Θ i).base.f
    let U : T18C4Lab p.d → Set (Space p.d) := fun i => (t18c4Θ Θ i).base.U
    -- the record's contract, at the labels
    (∀ i, T18C7CtrR p.ξ.1 c K (t18c4Θ Θ i) (t18c4zR i) (t18c4radR i) (f i) (U i) c₁) ∧
    (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) ∧
    (∀ i, Continuous (f i)) ∧ (∀ i, IsOpen (U i)) ∧
    (∀ i w, (t18c4Θ Θ i).base.f w = f i w) ∧
    (∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) ∧
    (∀ i, U i ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i)) ∧
    (∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) ∧
    (∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i)) ∧
    (∀ i, (t18c4Θ Θ i).base.U ⊆ U i) ∧ (∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁) ∧
    (∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0) ∧
    (∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i)) ∧
    (∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b) ∧
    (∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < K.ρc * t18c4radR i}) ∧
    (∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W) ∧
    (∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i)) ∧
    (∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (K.rI * c (t18c4radR i))) ∧
    (∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (K.rG * c (t18c4radR i))) := by
  intro f U
  have hctr : ∀ i : T18C4Lab p.d, T18C7CtrR p.ξ.1 c K (t18c4Θ Θ i) (t18c4zR i) (t18c4radR i)
      (fL i.1 (i.2.1 + 1) i.2.2) (UL i.1 (i.2.1 + 1) i.2.2) c₁ := fun i => hΘ i.1 (i.2.1 + 1) i.2.2
  have hr : ∀ i : T18C4Lab p.d, 0 < t18c4radR i := t18c4radR_pos
  have hbw : K.b_f ≤ K.wm := K.h_band.2.2.2
  -- the metric-carrying regions lie in the `wm`-ball
  have hreg : ∀ i : T18C4Lab p.d, ∀ w, w ∈ closure ((t18c4Θ Θ i).base.B ∪ (t18c4Θ Θ i).base.Bt ∪
      (t18c4Θ Θ i).base.Ui) → w ∈ s18CBall (t18c4zR i) (K.wm * t18c4radR i) := by
    intro i w hw
    have h := (hctr i).band hw
    exact h.2.trans (mul_le_mul_of_nonneg_right hbw (hr i).le)
  have hB : ∀ i : T18C4Lab p.d, (t18c4Θ Θ i).base.B ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i) :=
    fun i w hw => hreg i w (subset_closure (Or.inl (Or.inl hw)))
  have hfeq : ∀ i, f i = fL i.1 (i.2.1 + 1) i.2.2 := fun i => (hctr i).hf
  have hUeq : ∀ i, U i = UL i.1 (i.2.1 + 1) i.2.2 := fun i => (hctr i).hU
  refine ⟨fun i => ?_, fun z J k => ?_, fun i => (hctr i).adm.hf, fun i => (hctr i).adm.hU,
    fun i w => rfl, fun i => ?_, fun i => fun w hw => hB i ((hctr i).adm.hUB hw), fun i w => ?_,
    fun i w hw => hreg i w (subset_closure (Or.inr hw)), fun i => subset_rfl,
    fun i => (hctr i).hc1.le, fun i x h => h, fun i => ?_, fun i => ?_,
    fun i => ⟨(hctr i).adm.hW, (hctr i).hWin⟩, fun i w hw => ?_,
    fun i m w hw => hB i ((hctr i).adm.hbufB m hw), fun i => (hctr i).hrI.le,
    fun i => (hctr i).hrG.le⟩
  · have h := hctr i
    show T18C7CtrR p.ξ.1 c K (t18c4Θ Θ i) (t18c4zR i) (t18c4radR i) (t18c4Θ Θ i).base.f
      (t18c4Θ Θ i).base.U c₁
    rw [h.hf, h.hU]
    exact h
  · have h := hΘ z J k
    rw [h.hf, h.hU, h.hc1]
    exact h
  · have h := (hctr i).hsuppA
    rw [K.ρc_eq] at h
    show tsupport (t18c4Θ Θ i).base.f ⊆ _
    rw [(hctr i).hf]
    exact h
  · show (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * (t18c4Θ Θ i).base.f w)
    rw [(hctr i).hw w, (hctr i).hf]
  · rw [(hctr i).ha]
    have hc' := hc (t18c4radR i)
    exact ⟨mul_nonneg K.h_thr.1.le hc', mul_le_mul_of_nonneg_right haH hc'⟩
  · rw [(hctr i).hb]
    exact mul_le_mul_of_nonneg_right hbl (hc _)
  · have hsupp := (hctr i).hsupp
    have hw' : w ∈ tsupport (fL i.1 (i.2.1 + 1) i.2.2) := by
      apply subset_tsupport
      rw [Function.mem_support, ← hfeq i]
      exact hw.ne'
    exact (hsupp hw').1

/-! ## §22. F5: the H-builder's `hWork7` and the record's `Work` on F3's route

`T18F4O13C7bVH` (proved as `o16c7_o13c7bVH_holds`) takes `hWork7 : Work ω z j → t18WorkC7 … ω z j` at
the plain site `z` (unused in its proof, but a binder). The relocated predicate `t18WorkC7xL` holds at
`z` iff the extended predicate holds at `lat j z`, so it does not imply `t18WorkC7` at `z`. Repair: the
record's `Work` is the conjunction with the plain-site predicate. It stays local (both parts are local
on the wider annulus), D3a's crossing and the premise facts are unchanged, and the marginal costs one
more union term. -/

/-- Locality is monotone in the annulus. -/
theorem c7r4_locality_mono (p : Parameters) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    {W : Distribution p.d → Space p.d → ℤ → Prop} (hW : T18PDbWorkingLocality p a b W) :
    T18PDbWorkingLocality p a' b' W := by
  obtain ⟨V, ρ, G, hG, hV, hρ, hS, hN, hF⟩ := hW
  have hann : ∀ (z : Space p.d) (j : ℤ), ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j) ⊆
      ann z (a' * (64 : ℝ) ^ j) (b' * (64 : ℝ) ^ j) := by
    intro z j x hx
    have h64 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    have h1 : a' * (64 : ℝ) ^ j ≤ a * (64 : ℝ) ^ j := mul_le_mul_of_nonneg_right ha h64.le
    have h2 : b * (64 : ℝ) ^ j ≤ b' * (64 : ℝ) ^ j := mul_le_mul_of_nonneg_right hb h64.le
    exact ⟨lt_of_le_of_lt h1 hx.1, lt_of_lt_of_le hx.2 h2⟩
  exact ⟨V, ρ, G, hG, fun z j => (hV z j).trans (hann z j), hρ,
    fun z j => (hS z j).trans (hann z j), hN, hF⟩

/-- **The record's `Work` on F3's route**: the relocated extended predicate and C7's predicate at the
plain site. -/
def t18WorkC7xLD (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) : Prop :=
  t18WorkC7xL p D E c aH aO K Θ Cga M₀ lat h z j ∧ t18WorkC7 p D E c aH aO K Θ h z j

/-- **`t18WorkC7xLD` is local** at the relocated pair. -/
theorem c7r4_workXLD_locality (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d)
    (hlat : ∀ j z, ‖lat j z - z‖ ≤ K.a_f / 256 * (64 : ℝ) ^ j) :
    T18PDbWorkingLocality p (K.a_f / 128 - K.a_f / 256)
      (64 * (Real.sqrt p.d * K.b_f + 1) + K.a_f / 256)
      (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j) := by
  have h7 := c7r4_locality_mono p (a' := K.a_f / 128 - K.a_f / 256)
    (b' := 64 * (Real.sqrt p.d * K.b_f + 1) + K.a_f / 256)
    (by linarith [K.h_af]) (by linarith [K.h_af])
    (o3c7_WorkC7_locality_canonical p hQ hD hDpre hE hEpre c aH aO K Θ hΘ)
  exact o17loc_locality_and p
    (c7r4_workXL_locality p hQ hD hDpre hE hEpre c aH aO K Θ hΘ Cga M₀ lat hlat) h7

/-- **The premise facts of `t18WorkC7xLD`** at an idempotent site map: the extended predicate at the
site (`hWorkC7o`), factoring through the site map (`hfac`), and the H-builder's `hWork7`. -/
theorem c7r4_workXLD_facts (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) (hidem : ∀ j z, lat j (lat j z) = lat j z) :
    (∀ ω z j, t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat ω z j →
      t18WorkC7o p D E c aH aO K Θ Cga M₀ ω (lat j z) j) ∧
    (∀ ω z j, t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat ω z j →
      t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat ω (lat j z) j) ∧
    (∀ ω z j, t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat ω z j →
      t18WorkC7 p D E c aH aO K Θ ω z j) := by
  refine ⟨fun ω z j h => h.1.1, fun ω z j h => ⟨?_, h.1.1.1⟩, fun ω z j h => h.2⟩
  show t18WorkC7x p D E c aH aO K Θ Cga M₀ ω (lat j (lat j z)) j
  rw [hidem]
  exact h.1

/-- D3a's working crossing for `t18WorkC7xLD` at `gOf = lat`. -/
theorem c7r4_workCrossing_of_workXLD (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hlat : ∀ j z, ‖lat j z - z‖ ≤ δ * (64 : ℝ) ^ j) (ω : Distribution p.d) :
    T18PDc3aWorkCrossing (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω)
      (fun z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat ω z j) lat aH :=
  fun z j hz => c7r4_workCrossing_of_workXL p D E c aH aO K Θ Cga M₀ lat hδ hlat ω z j hz.1

/-- Good levels of a conjunction (union bound). -/
theorem c7r4_goodLevel_and (p : Parameters) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    {W₁ W₂ : Distribution p.d → Space p.d → ℤ → Prop} {j : ℤ}
    (h₁ : j ∈ t18pdbGoodLevels p q₁ W₁) (h₂ : j ∈ t18pdbGoodLevels p q₂ W₂) :
    j ∈ t18pdbGoodLevels p (q₁ + q₂) (fun h z j => W₁ h z j ∧ W₂ h z j) := by
  intro z
  have hsub : {h | ¬ (W₁ h z j ∧ W₂ h z j)} ⊆ {h | ¬ W₁ h z j} ∪ {h | ¬ W₂ h z j} := by
    intro h hh
    by_cases h1 : W₁ h z j
    · exact Or.inr (fun h2 => hh ⟨h1, h2⟩)
    · exact Or.inl h1
  calc i11Law p {h | ¬ (W₁ h z j ∧ W₂ h z j)}
      ≤ i11Law p ({h | ¬ W₁ h z j} ∪ {h | ¬ W₂ h z j}) := measure_mono hsub
    _ ≤ i11Law p {h | ¬ W₁ h z j} + i11Law p {h | ¬ W₂ h z j} := measure_union_le _ _
    _ ≤ ENNReal.ofReal q₁ + ENNReal.ofReal q₂ := add_le_add (h₁ z) (h₂ z)
    _ = ENNReal.ofReal (q₁ + q₂) := (ENNReal.ofReal_add hq₁ hq₂).symm

/-- **`hbadW` for `t18WorkC7xLD`** (the record's `Work`): `c7r4_hbadWL`'s statement for the conjoined
predicate. -/
theorem c7r4_hbadWLD (p : Parameters) (hQ : 0 < Q p) (K₀ : T18C7Consts) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        K.a_f = K₀.a_f → K.b_f = K₀.b_f →
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        ∀ (Cga : ℝ) (M₀ : ℕ) (lat : ℤ → Space p.d → Space p.d),
        (∀ j z, ‖lat j z - z‖ ≤ K₀.a_f / 256 * (64 : ℝ) ^ j) →
        ∀ (pUp : ℝ), 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c)
            (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j)
            (t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j))
            AUp Lcap ρ ε R) ≤ pUp / 48 := by
  obtain ⟨-, -, -, ha, hab⟩ := c7r4_relocPair p.d K₀
  obtain ⟨q₀, hq₀, H⟩ := o16c7_hbadW_of_local p hQ ha hab
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H⟩ := H D E hD hDpre hE hEpre c hc hprof
  refine ⟨AH₀, hAH₀, fun AUp hAUp aH aO K Θ haf hbf hctr Cga M₀ lat hlat pUp hpUp Lcap ρ hρ => ?_⟩
  have hlat' : ∀ j z, ‖lat j z - z‖ ≤ K.a_f / 256 * (64 : ℝ) ^ j := by rw [haf]; exact hlat
  have hloc := c7r4_workXLD_locality p hQ hD hDpre hE hEpre c aH aO K Θ hctr Cga M₀ lat hlat'
  rw [haf, hbf] at hloc
  exact H AUp hAUp _ hloc pUp hpUp Lcap ρ hρ

/-! ## §23. F4: the uniform sup bound of the templates (the H-builder's `hfb`)

`o13c7b_builder_at` (inside `o16c7_o13c7bVH_holds`) needs `hfb : ∀ i z, |f i z| ≤ fb` for one constant
`fb` fixed before `ε`. O1C7F's statement gives only a Cameron–Martin bound. The certificate input's
template family is finite and every template is continuous with compact support, so the placed
templates are uniformly bounded; `T18F4O1C7Fb` is O1C7F with that conjunct added, proved from the same
input by O1C7F's own route. -/

/-- The placed templates of a finite family are uniformly bounded. -/
theorem c7r4_sup_placed {d : ℕ} (Kf : ℕ → T18C7Consts)
    (T : ℕ → T18O1Template d × Set (Space d)) (hfin : (range T).Finite)
    (hT : ∀ k, O1BoxOKC7r (Kf k) (T k)) :
    ∃ fb : ℝ, 0 ≤ fb ∧ ∀ (z : Space d) (r : ℝ) (k : ℕ) (w : Space d),
      |t18o1PlaceF (T k).1 z r w| ≤ fb := by
  classical
  obtain ⟨M, hM0, hM⟩ := o1real_finite_uniform T hfin
    (fun τD C => ∀ w, |τD.1.f w| ≤ C)
    (fun _ _ _ h hle w => (h w).trans hle)
    (fun k => by
      obtain ⟨C, hC⟩ := (T k).1.f.continuous.bounded_above_of_compact_support
        (o1c7_hasCompactSupport (hT k).1.1)
      refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
      have := hC w
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _))
  exact ⟨M, hM0, fun z r k w => hM k _⟩

/-- **O1C7F with the templates' uniform sup bound** (`T18F4O1C7F` plus `∃ fb, ∀ z J k w,
|fL z J k w| ≤ fb`). -/
def T18F4O1C7Fb (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η →
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
          (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
            UL z J k = UL z J (k % N)) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η

/-- **`T18F4O1C7Fb` at one input** (`o1c7F_at_of_certS`'s proof with the sup conjunct). -/
theorem c7r4_o1c7Fb_at (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ c₁ : ℝ) (K₀ : T18C7Consts) {η : ℝ} (hη : 0 < η)
    (HC0 : O1CertInputC7rS p D E c c₁ ARev pRev b₂ (η / 2) K₀) :
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
          (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
            UL z J k = UL z J (k % N)) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨θa, r₀, v, hθa, hlo, hhi, hv, HC⟩ := HC0
  obtain ⟨ρ', T, σR, m, u, θb, hρ0, hρ1, hfin, hok, hθb, hR⟩ :=
    o1box_inputG_of_cert p D E c ARev pRev b₂ (η / 2) _ _ v HC
  have hr : ∀ J : ℤ, (0 : ℝ) < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  have hd : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hBB := t18pdbc_boundedBalls p hQ
  let WorkO : ℤ → Distribution p.d → Space p.d → ℤ → Prop := fun σ h z J =>
    t18pdc3bWork p D E (fun z' J' k => o1certPlaceC7S p.ξ.1 c c₁ (T σ k) z' ((64 : ℝ) ^ J')) h
      (z + v J) J
  have hW : ∀ σ z J, NullMeasurableSet {h | WorkO σ h z J} (i11Law p) := by
    intro σ z J
    obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
    obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
    exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2)
      (fun z' J' k => o1certPlaceC7S p.ξ.1 c c₁ (T σ k) z' ((64 : ℝ) ^ J'))
      (fun z' J' k => (o1box_C7r_ctr p.ξ.1 c c₁ (T σ k).1 (hok σ k).2 z' (hr J')).1.adm)
      (fun z' J' k => (o1box_C7r_ctr p.ξ.1 c c₁ (T σ k).1 (hok σ k).2 z' (hr J')).1.armAdm)
      (z + v J) J
  obtain ⟨σ₀, hσ₀⟩ := o1p_marginal_of_boxRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hρ0 hρ1 b₂ WorkO hW (o1placedCen v u) hθb hη2 σR hR
  refine ⟨θa, r₀, ρ', v, hθa, hlo, hhi, hv, hρ0, hρ1, fun σ₁ => ?_⟩
  set σ : ℤ := max σ₁ σ₀ with hσdef
  refine ⟨σ, le_max_left _ _, ?_⟩
  have hne : (range (T σ)).Nonempty := ⟨T σ 0, mem_range_self 0⟩
  obtain ⟨tb, htbS, htb⟩ := Set.exists_min_image (range (T σ)) (fun t => t.1.b') (hfin σ) hne
  obtain ⟨tr, htrS, htr⟩ := Set.exists_max_image (range (T σ)) (fun t => t.1.rG) (hfin σ) hne
  obtain ⟨kb, rfl⟩ := htbS
  obtain ⟨kr, rfl⟩ := htrS
  set K : T18C7Consts := o1c7Rec K₀ (T σ kb).1.b' (T σ kr).1.rG (T σ kb).1.h_thr.2.1
    (T σ kr).1.h_thr.2.2.2.2 with hKdef
  have hagK : ∀ k, O1BoxAgreeC7 (T σ k).1 K := fun k => (hok σ k).1
  have hokK : ∀ k, O1BoxOKC7r K (T σ k).2 := fun k =>
    o1c7_okC7r_congr (K₂ := K) (hok σ k).1.1 (hok σ k).1.2.1 (hok σ k).1.2.2.1
      (hok σ k).1.2.2.2.2.2.2.2.2.2.2.2.2 (hok σ k).2
  obtain ⟨N, hN0, hNocc⟩ := o1c7F_exists_period (T σ) (hfin σ)
  let Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d := fun z J k =>
    o1boxPlaceC7 p.ξ.1 c c₁ K (T σ (k % N)).2.1 z ((64 : ℝ) ^ J)
  have hfin2 : (range fun k => (T σ k).2).Finite := by
    have : (range fun k => (T σ k).2) = Prod.snd '' range (T σ) := range_comp Prod.snd (T σ)
    rw [this]; exact (hfin σ).image _
  obtain ⟨M, hM0, hM⟩ := o1c7_cm_placed hd (fun _ => K) (fun k => (T σ k).2) hfin2 hokK
  obtain ⟨fb, hfb0, hfb⟩ := c7r4_sup_placed (fun _ => K) (fun k => (T σ k).2) hfin2 hokK
  have hper : ∀ z J k, Θ z J k = Θ z J (k % N) := by
    intro z J k
    simp only [Θ, Nat.mod_mod]
  refine ⟨K, fun z J k => (Θ z J k).base.f, fun z J k => (Θ z J k).base.U, Θ,
    o1c7Rec_agree K₀ _ _ _ _,
    fun z J k => (o1box_C7r_ctr p.ξ.1 c c₁ K (hokK (k % N)) z (hr J)).1,
    ⟨M, hM0, fun z J k => hM z _ (hr J) (k % N)⟩,
    ⟨fb, hfb0, fun z J k w => hfb z _ (k % N) w⟩,
    ⟨N, hN0, fun z J k => ⟨hper z J k, congrArg (fun θ => θ.base.f) (hper z J k),
      congrArg (fun θ => θ.base.U) (hper z J k)⟩⟩,
    fun j hj z x _ => ?_⟩
  have hsub : {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)} ⊆
      {h | ¬ WorkO σ h z (j + σ)} := by
    intro h hn ⟨k, hk⟩
    obtain ⟨m, hmN, hTm⟩ := hNocc k
    refine hn ⟨m, ?_⟩
    show h ∈ t18pdc3bEvent D E _ _
      (o1boxPlaceC7 p.ξ.1 c c₁ K (T σ (m % N)).2.1 (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))
    rw [Nat.mod_eq_of_lt hmN, hTm]
    exact o1c7_event_mono D E p.ξ.1 c c₁ (hagK k) (htb _ (mem_range_self k))
      (htr _ (mem_range_self k)) (T σ k).2.1 _ (hc (j + σ)).le hk
  calc i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
        {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)})
      ≤ i11Law p {h | ¬ WorkO σ h z (j + σ)} :=
        measure_mono (inter_subset_right.trans hsub)
    _ ≤ ENNReal.ofReal (2 * (η / 2)) := hσ₀ σ (le_max_right _ _) j hj z
    _ = ENNReal.ofReal η := by rw [mul_div_cancel₀ η two_ne_zero]

/-- **`T18F4O1C7Fb` from the list's only open field** (`O1CertSConstructInputAll`), as
`o1c7F_of_construct`. -/
theorem c7r4_o1c7Fb_of_construct (p : Parameters) (H : O1CertSConstructInputAll p) :
    T18F4O1C7Fb p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact c7r4_o1c7Fb_at p hQ hD hDpre hE hEpre c (fun J => (hc _ (zpow_pos (by norm_num) J)).1)
    ARev pRev hp0 hp1 b₂ c₁ K₀ hη
    (o1certs_holds_all p H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η / 2)
      (half_pos hη))

/-! ## §24. The H-builder's `hterm` at the design grid -/

/-- Every grid label is in the window: `64^{j+1} ≤ εR`. -/
theorem c7r4Grid_window {d M J : ℕ} [NeZero M] {mesh : ℤ → ℝ} {Csm : ℝ} (x y : Space d) (ε R : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin d → ZMod M)) × Fin J × ℕ) :
    ∀ i ∈ c7r4Grid d M J mesh Csm x y ε R b, (64 : ℝ) ^ (i.2.1 + 1) ≤ ε * R := by
  classical
  intro i hi
  unfold c7r4Grid at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hk).2.2.2.2.2.1

/-- **`hterm` at the design grid**: the chain's terminal term at a grid label is at most its value at
the level gap `(1 − ν) log₆₄ ε⁻¹ − 3`, so an `ε`-only smallness condition (`hsmall`) gives the H-builder's
`hterm`. -/
theorem c7r4_hterm_design {d M J : ℕ} [NeZero M] {mesh : ℤ → ℝ} {Csm : ℝ}
    (pt₁ pt₂ : ℝ → (Fin d → ℚ) → Space d) {εc ν B₀ C AUp εMax₀ : ℝ} (hεc : 0 < εc)
    (hν0 : 0 ≤ ν) (hεM : εMax₀ ≤ 1)
    (hsmall : ∀ ε ∈ Ioo 0 εMax₀, (εc / (1 + εc)) ^ ((1 - ν) * Real.logb 64 ε⁻¹ - 3) *
      (AUp + 2 * s18RecEta B₀ C ε) ≤ ε ^ B₀ / 2)
    (hAη : ∀ ε ∈ Ioo 0 εMax₀, 0 ≤ AUp + 2 * s18RecEta B₀ C ε) :
    ∀ ε ∈ Ioo 0 εMax₀, ∀ R, 0 < R → ∀ (e : (Fin d → ℚ) × (Fin d → ℚ)) b,
      ∀ i ∈ c7r4Grid d M J mesh Csm (pt₁ R e.1) (pt₂ R e.2) ε R b,
      (εc / (1 + εc)) ^ (t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 2)).toNat *
        (AUp + 2 * s18RecEta B₀ C ε) ≤ ε ^ B₀ / 2 := by
  intro ε hε R hR e b i hi
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 hεM
  have hwin := c7r4Grid_window (M := M) (J := J) (mesh := mesh) (Csm := Csm) _ _ ε R b i hi
  have hgap := escC7_level_gap hε.1 hε1 hν0 hR hwin
  set n : ℤ := t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 2) with hn
  have hn' : (1 - ν) * Real.logb 64 ε⁻¹ - 3 ≤ ((n.toNat : ℕ) : ℝ) := by
    have h1 : (1 - ν) * Real.logb 64 ε⁻¹ - 3 < (n : ℝ) := by
      have : ((t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 1) : ℤ) : ℝ) = (n : ℝ) + 1 := by
        rw [hn]; push_cast; ring
      linarith
    have h2 : (n : ℝ) ≤ ((n.toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat n
    linarith
  have hq0 : 0 < εc / (1 + εc) := by positivity
  have hq1 : εc / (1 + εc) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hpow : (εc / (1 + εc)) ^ n.toNat ≤
      (εc / (1 + εc)) ^ ((1 - ν) * Real.logb 64 ε⁻¹ - 3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hn'
  exact (mul_le_mul_of_nonneg_right hpow (hAη ε hε)).trans (hsmall ε hε)

/-- `q^{(1−ν) log₆₄ ε⁻¹} = ε^{κ}` with `κ = (1 − ν) log(1/q) / log 64`. -/
theorem c7r4_rpow_logb {q ε ν : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    q ^ ((1 - ν) * Real.logb 64 ε⁻¹) = ε ^ ((1 - ν) * Real.log q⁻¹ / Real.log 64) := by
  rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hε, Real.logb, Real.log_inv, Real.log_inv]
  congr 1
  have h64 : Real.log 64 ≠ 0 := by positivity
  field_simp

/-- **`hterm`'s smallness condition holds for small `ε`** once `B₀ < (1 − ν) log((1+εc)/εc) / log 64`
(the order: `B₀` and `ν` first, then O9-PC's `εc` small). -/
theorem c7r4_hterm_small {εc ν B₀ C AUp : ℝ} (hεc : 0 < εc) (hB₀ : 0 ≤ B₀) (hC : 0 < C)
    (hκ : B₀ < (1 - ν) * Real.log ((1 + εc) / εc) / Real.log 64) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo 0 ε₀,
      (εc / (1 + εc)) ^ ((1 - ν) * Real.logb 64 ε⁻¹ - 3) * (AUp + 2 * s18RecEta B₀ C ε) ≤
        ε ^ B₀ / 2 := by
  set q := εc / (1 + εc) with hqdef
  have hq0 : 0 < q := by positivity
  have hqinv : q⁻¹ = (1 + εc) / εc := by rw [hqdef, inv_div]
  set κ := (1 - ν) * Real.log q⁻¹ / Real.log 64 with hκdef
  have hκB : 0 < κ - B₀ := by rw [hκdef, hqinv]; linarith
  set A' := |AUp| + 1 / (4 * C) + 1 with hA'
  have hA'0 : 0 < A' := by positivity
  set t := q ^ (3 : ℝ) / (2 * A') with ht
  have ht0 : 0 < t := by positivity
  refine ⟨min 1 (t ^ (κ - B₀)⁻¹), lt_min one_pos (Real.rpow_pos_of_pos ht0 _), min_le_left _ _,
    fun ε hε => ?_⟩
  have hε0 := hε.1
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεt : ε < t ^ (κ - B₀)⁻¹ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  -- `ε^{κ−B₀} ≤ t`
  have hpow : ε ^ (κ - B₀) ≤ t := by
    have h1 : ε ^ (κ - B₀) ≤ (t ^ (κ - B₀)⁻¹) ^ (κ - B₀) :=
      Real.rpow_le_rpow hε0.le hεt.le hκB.le
    rwa [← Real.rpow_mul ht0.le, inv_mul_cancel₀ hκB.ne', Real.rpow_one] at h1
  -- the cap's `η ≤ 1/(8C)`
  have hη : AUp + 2 * s18RecEta B₀ C ε ≤ A' := by
    have he : ε ^ (B₀ + 1) ≤ 1 := Real.rpow_le_one hε0.le hε1.le (by linarith)
    have h8 : ε ^ (B₀ + 1) / (8 * C) ≤ 1 / (8 * C) :=
      div_le_div_of_nonneg_right he (by positivity)
    have hη' : s18RecEta B₀ C ε ≤ 1 / (8 * C) := max_le h8 (by positivity)
    have : 2 * (1 / (8 * C)) = 1 / (4 * C) := by field_simp; ring
    have hab := le_abs_self AUp
    linarith
  -- the split `q^{(1−ν)L − 3} = q^{-3} ε^κ`
  have hsplit : q ^ ((1 - ν) * Real.logb 64 ε⁻¹ - 3) = ε ^ κ / q ^ (3 : ℝ) := by
    rw [Real.rpow_sub hq0, c7r4_rpow_logb hq0 hε0]
  have hεκ : ε ^ κ = ε ^ (κ - B₀) * ε ^ B₀ := by
    rw [← Real.rpow_add hε0]; ring_nf
  have hq3 : 0 < q ^ (3 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hεB : 0 < ε ^ B₀ := Real.rpow_pos_of_pos hε0 _
  have hsum0 : 0 ≤ AUp + 2 * s18RecEta B₀ C ε ∨ AUp + 2 * s18RecEta B₀ C ε < 0 := le_or_gt _ _
  rw [hsplit, hεκ]
  rcases hsum0 with h0 | h0
  · calc ε ^ (κ - B₀) * ε ^ B₀ / q ^ (3 : ℝ) * (AUp + 2 * s18RecEta B₀ C ε)
        ≤ t * ε ^ B₀ / q ^ (3 : ℝ) * A' := by
          apply mul_le_mul _ hη h0 (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hεB.le) hq3.le
      _ = ε ^ B₀ / 2 := by rw [ht]; field_simp
  · have : ε ^ (κ - B₀) * ε ^ B₀ / q ^ (3 : ℝ) * (AUp + 2 * s18RecEta B₀ C ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
    linarith

/-- The list gives O1C7F with the templates' sup bound (F4). -/
theorem T18F4ObligationsC7d.o1Fb {p : Parameters} (h : T18F4ObligationsC7d p) : T18F4O1C7Fb p :=
  c7r4_o1c7Fb_of_construct p h.o1

/-! ## §25. P5: the box record's adjustment before O1C7F (`a'`, `rI` lowered, `ℓp` raised)

`hΘa` needs `K.a' ≤ aH`, `hinact` needs `K.rI < C·a/32` and `hAHoK` needs `AHo ≤ K.ℓp`. O1C7F's
template record agrees with the box record on `a', rI, ℓp` (`O1BoxAgreeC7`), and `T18C7Consts` asks
only `0 < a'`, `0 < rI`, `ℓm ≤ ℓp`; so the box record is adjusted before O1C7F is called (as
`o17locRaise` does for `Hm`, `βm`). The box constants `a_f, b_f` (hence O4's `q₀`) are unchanged. -/

/-- The adjusted box record. -/
def c7r4Adjust (K₀ : T18C7Consts) (a'' rI'' ℓ'' : ℝ) (ha : 0 < a'') (hr : 0 < rI'') :
    T18C7Consts :=
  { K₀ with
    a' := min K₀.a' a''
    rI := min K₀.rI rI''
    ℓp := max K₀.ℓp ℓ''
    h_clk := ⟨K₀.h_clk.1, K₀.h_clk.2.trans (le_max_left _ _)⟩
    h_thr := ⟨lt_min K₀.h_thr.1 ha, K₀.h_thr.2.1, K₀.h_thr.2.2.1, lt_min K₀.h_thr.2.2.2.1 hr,
      K₀.h_thr.2.2.2.2⟩ }

theorem c7r4Adjust_spec (K₀ : T18C7Consts) (a'' rI'' ℓ'' : ℝ) (ha : 0 < a'') (hr : 0 < rI'') :
    (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).a_f = K₀.a_f ∧ (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).b_f = K₀.b_f ∧
    (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).Hm = K₀.Hm ∧ (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).βm = K₀.βm ∧
    (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).wm = K₀.wm ∧
    (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).a' ≤ a'' ∧ (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).rI ≤ rI'' ∧
    ℓ'' ≤ (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr).ℓp :=
  ⟨rfl, rfl, rfl, rfl, rfl, min_le_right _ _, min_le_right _ _, le_max_right _ _⟩

/-- **The template record inherits the adjustment** (through `O1BoxAgreeC7`). -/
theorem c7r4Adjust_agree {K K₀ : T18C7Consts} {a'' rI'' ℓ'' : ℝ} {ha : 0 < a''} {hr : 0 < rI''}
    (hag : O1BoxAgreeC7 K (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr)) :
    K.a_f = K₀.a_f ∧ K.b_f = K₀.b_f ∧ K.a' ≤ a'' ∧ K.rI ≤ rI'' ∧ ℓ'' ≤ K.ℓp ∧ K.wm = K₀.wm := by
  obtain ⟨h1, h2, -, -, -, -, -, h8, h9, -, h11, -, h13⟩ := hag
  have hs := c7r4Adjust_spec K₀ a'' rI'' ℓ'' ha hr
  refine ⟨h1.trans hs.1, h2.trans hs.2.1, h9 ▸ hs.2.2.2.2.2.1, h11 ▸ hs.2.2.2.2.2.2.1,
    h8 ▸ hs.2.2.2.2.2.2.2, h13.trans hs.2.2.2.2.1⟩

/-! ## §26. P5: the record's capped `F` and uncapped `Fs` -/

/-- The uncapped sum of the labels' bumps (the record's `Fs`, the builder's and the ledger's `F`). -/
def c7r4Fs {d : ℕ} (f : T18C4Lab d → Space d → ℝ) (hf : ∀ i, Continuous (f i))
    (Z : Finset (T18C4Lab d)) : C(Space d, ℝ) :=
  ⟨fun w => ∑ i ∈ Z, f i w, continuous_finsetSum _ (fun i _ => hf i)⟩

open Classical in
/-- The capped sum (the record's `F`): the sum on `|Z| ≤ k`, zero beyond. -/
def c7r4Fcap {d : ℕ} (f : T18C4Lab d → Space d → ℝ) (hf : ∀ i, Continuous (f i)) (k : ℕ)
    (Z : Finset (T18C4Lab d)) : C(Space d, ℝ) :=
  if Z.card ≤ k then c7r4Fs f hf Z else 0

theorem c7r4Fs_apply {d : ℕ} (f : T18C4Lab d → Space d → ℝ) (hf : ∀ i, Continuous (f i))
    (Z : Finset (T18C4Lab d)) (w : Space d) : c7r4Fs f hf Z w = ∑ i ∈ Z, f i w := rfl

/-- **The record's `hFs`**: the capped and uncapped sums agree on `|Z| ≤ k`. -/
theorem c7r4Fcap_eq {d : ℕ} (f : T18C4Lab d → Space d → ℝ) (hf : ∀ i, Continuous (f i)) {k : ℕ}
    {Z : Finset (T18C4Lab d)} (hZ : Z.card ≤ k) : c7r4Fcap f hf k Z = c7r4Fs f hf Z := by
  classical
  unfold c7r4Fcap
  simp only [hZ, ↓reduceIte]

/-- **The record's `hF`**: the capped sum is CM-bounded by `k·M₁` when every bump is CM-bounded by
`M₁` (O1C7F's CM conjunct). -/
theorem c7r4Fcap_cm {d : ℕ} (f : T18C4Lab d → Space d → ℝ) (hf : ∀ i, Continuous (f i)) (k : ℕ)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hfM : ∀ i, IsCMBounded (f i) M₁) (Z : Finset (T18C4Lab d)) :
    IsCMBounded (c7r4Fcap f hf k Z) (k * M₁) := by
  classical
  unfold c7r4Fcap
  by_cases hZ : Z.card ≤ k
  · simp only [hZ, ↓reduceIte]
    have h := IsCMBounded.sum Z (fun i _ => hf i) (fun i _ => hfM i)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hM₁)
  · simp only [hZ, ↓reduceIte]
    intro φ
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
      abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hM₁) (logNorm_nonneg _)

/-- **The record's `hCertM`**: the labels' certificates are null-measurable (S17's working events for
admissible arm data, `t18d1r4_nullMeasurable_event`). -/
theorem c7r4_hCertM (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    ∀ i, NullMeasurableSet (t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) (i11Law p) := by
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
  intro i
  exact t18d1r4_nullMeasurable_event p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
    (hGD.and hGE) _ (t18c4zR i) (fun h hh => hvD h hh.1 _ _) (fun h hh => hvE h hh.2 _ _)
    (t18c4Θ Θ i) (hΘ i.1 (i.2.1 + 1) i.2.2).adm (hΘ i.1 (i.2.1 + 1) i.2.2).armAdm

/-! ## §27. P5: the menu facts (T08-GA) and the almost-sure facts -/

/-- **The menu facts of the record** (T08-GA's menus): membership in `K_{0,R}`, the two bands used by
the selection link, the open shell `R/4 < ρ < 4R` (`hptS`), distinct ends (`hxy`) and the access
regions. -/
theorem c7r4_menuFacts (p : Parameters) (D : Rule p) (c : ℝ → ℝ) :
    (∀ R, 0 < R → ∀ q, t08gaPt₁ p D c R q ∈ cappedConstraint (0 : Space p.d) R) ∧
    (∀ R, 0 < R → ∀ q, t08gaPt₂ p D c R q ∈ cappedConstraint (0 : Space p.d) R) ∧
    (∀ R, 0 < R → ∀ q, cubicalRadius (t08gaPt₁ p D c R q) ≤ 5 * R / 4) ∧
    (∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (t08gaPt₂ p D c R q)) ∧
    (∀ R, 0 < R → ∀ q,
      (R / 4 < cubicalRadius (t08gaPt₁ p D c R q - 0) ∧
        cubicalRadius (t08gaPt₁ p D c R q - 0) < 4 * R) ∧
      (R / 4 < cubicalRadius (t08gaPt₂ p D c R q - 0) ∧
        cubicalRadius (t08gaPt₂ p D c R q - 0) < 4 * R)) ∧
    (∀ R, 0 < R → ∀ q q', t08gaPt₁ p D c R q ≠ t08gaPt₂ p D c R q') ∧
    (∀ R, t08gaU₁ p D c R ⊆ cappedConstraint (0 : Space p.d) R) ∧
    (∀ R, t08gaU₂ p D c R ⊆ cappedConstraint (0 : Space p.d) R) := by
  refine ⟨fun R hR q => t08ga_pt₁_mem D c hR q, fun R hR q => t08ga_pt₂_mem D c hR q,
    fun R hR q => ?_, fun R hR q => ?_, fun R hR q => ?_, fun R hR q q' => t08ga_pt_ne D c hR q q',
    t08ga_U₁_sub D c, t08ga_U₂_sub D c⟩
  · have := (t08ga_pt₁_radius D c hR q).2
    rwa [sub_zero] at this
  · have := (t08ga_pt₂_radius D c hR q).1
    rwa [sub_zero] at this
  · obtain ⟨h1, h2⟩ := t08ga_pt₁_radius D c hR q
    obtain ⟨h3, h4⟩ := t08ga_pt₂_radius D c hR q
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **The almost-sure facts** `o14c7_holds` takes: the good fields of `D` and `E`, and finite internal
distance between the menu points. -/
theorem c7r4_aeFacts (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ) :
    (∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D) ∧ (∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E) ∧
    ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨t08gaPt₁ p D c R e.1, t08ga_pt₁_mem D c hR e.1⟩,
          ⟨t08gaPt₂ p D c R e.2, t08ga_pt₂_mem D c hR e.2⟩) < ⊤ := by
  have hB := I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ)
  obtain ⟨-, -, -, -, hptS, -⟩ := c7r4_menuFacts p D c
  exact ⟨s18GoodField_ae_of_balls p hB hD hDpre, s18GoodField_ae_of_balls p hB hE hEpre,
    t18_hfinae_of_openShell_xferA p (t18pdbc_xferA p hQ) D hD (t08gaPt₁ p D c) (t08gaPt₂ p D c)
      (fun R hR q => t08ga_pt₁_mem D c hR q) (fun R hR q => t08ga_pt₂_mem D c hR q) hptS⟩

/-! ## §28. P5: the span constant `Λ'` raised (O11's `Λspan ≤ K.Λ'`) -/

/-- The box record with `Λ'` (and `A'`, to keep `Λ' ≤ A'`) raised to `Λs`. -/
def c7r4AdjustΛ (K₀ : T18C7Consts) (Λs : ℝ) : T18C7Consts :=
  { K₀ with
    Λ' := max K₀.Λ' Λs
    A' := max K₀.A' Λs
    h_thr := ⟨K₀.h_thr.1, K₀.h_thr.2.1, lt_max_of_lt_left K₀.h_thr.2.2.1, K₀.h_thr.2.2.2.1,
      K₀.h_thr.2.2.2.2⟩
    h_span := ⟨lt_max_of_lt_left K₀.h_span.1, max_le_max K₀.h_span.2 le_rfl⟩ }

/-- **The template record inherits the raise** (through `O1BoxAgreeC7`); the box constants and the
other adjusted constants are unchanged. -/
theorem c7r4AdjustΛ_agree {K K₀ : T18C7Consts} {Λs : ℝ} (hag : O1BoxAgreeC7 K (c7r4AdjustΛ K₀ Λs)) :
    K.a_f = K₀.a_f ∧ K.b_f = K₀.b_f ∧ K.a' = K₀.a' ∧ K.rI = K₀.rI ∧ K.ℓp = K₀.ℓp ∧
      K.wm = K₀.wm ∧ K.Hm = K₀.Hm ∧ K.βm = K₀.βm ∧ Λs ≤ K.Λ' := by
  obtain ⟨h1, h2, -, h4, -, h6, -, h8, h9, -, h11, h12, h13⟩ := hag
  exact ⟨h1, h2, h9, h11, h8, h13, h4, h6, h12 ▸ le_max_right _ _⟩

/-- **The builder's `hharmsIn`** (O5C7, landed) at any contract-satisfying template family. -/
theorem c7r4_harmsIn (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) : T18HarmsInputC7 p D c K Θ :=
  o5c7_F4O5C7_holds p D c K Θ hΘ

/-! ## §29. F6: the per-threshold profile levels and the record C7e

The record C7d is per threshold `b₂`, but its `hlabCR` and `hlabLCV` assume the density of
`t18pdaProfLevels … σ`, the union over **all** thresholds of the shifted capped good levels. One record's
certificate (O1C7F at its own `b₂`) is controlled only at `capLevels b₂ + σ`, and the union is the
largest of the per-threshold sets (`CappedWitness` gets harder as the threshold grows). C7e is C7d with
the profile set narrowed to the record's own threshold, `c7r4ProfAt … b₂ σ`. The consumer
`i11_suppressionPredecessors_of_coresC7d` is generic in `Gprof`, and C7e is weaker than C7d
(`c7r4_recordC7e_of_C7d`). -/

section F6
open LQGMetric.MetricGeometry

/-- **The per-threshold profile levels** (F6): the levels `J` with `J − σ` a reverse capped good level at
the record's own threshold `b₂`. -/
def c7r4ProfAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (σ : ℤ) : Set ℤ :=
  {J | J - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂}

/-- The per-threshold profile levels lie in the union `t18pdaProfLevels`. -/
theorem c7r4ProfAt_sub {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {ARev pRev b₂ : ℝ} (σ : ℤ)
    (hb : T18PDaRange p D E b₂) :
    c7r4ProfAt p D E c ARev pRev b₂ σ ⊆ t18pdaProfLevels p D E c ARev pRev σ :=
  fun _ hJ => ⟨b₂, hb, hJ⟩

/-- **The transport field at one threshold** (`htransport` of the consumer, for `Gprof := c7r4ProfAt`). -/
theorem c7r4ProfAt_transport (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (σ : ℤ) :
    ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ c7r4ProfAt p D E c ARev pRev b₂ σ := by
  intro j hj
  show j + σ - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂
  simpa using hj

open Classical in
/-- **C7e (F6's repair): C7d with the per-threshold profile set.** Verbatim
`S18PairPredecessorDataRPdC7d`, except that `hlabCR` and `hlabLCV` assume the density of
`c7r4ProfAt … b₂ σ` (the record's own threshold) instead of `t18pdaProfLevels … σ` (all thresholds). -/
inductive S18PairPredecessorDataRPdC7e (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ b₂ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      -- F-CM: the uncapped sums the cores and the ledger use; `F` (capped, CM-bounded) agrees on `|Z| ≤ k`
      (Fs : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab → C(Space p.d, ℝ))
      (hFs : ∀ ε R e b m Z, Z.card ≤ k → F ε R e b m Z = Fs ε R e b Z)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      -- R-D4(0): additive record data
      (zR : Lab → Space p.d)
      (radR : Lab → ℝ)
      (hradR : ∀ i, 0 < radR i)
      -- every label's bump lives inside the inner hole of its own middle shell
      (hsuppA : ∀ i, tsupport (f i) ⊆
        {w | radR i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * radR i})
      -- §I1/§I2: the label constants and the strengthened contract (replaces `ρc Hm αm βm hΘ`)
      (K : T18C7Consts)
      (Θ : Lab → T18PDc3bArmData p.d)
      (hΘ : ∀ i, T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (radR i) (f i) (U i) c₁)
      -- unchanged: the certificates are null-measurable
      (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
      (aD : ℝ)
      (haD : 0 < aD)
      -- §I1: the crossing charge is at most the insertion charge the contract certifies
      (haDK : aD ≤ K.a')
      -- QAUDIT-9 §L2 (ruling Q65): the mesoscopic exponent (the assembly reads `c7Nν ε ν`)
      (ν : ℝ)
      (hν : 0 < ν ∧ ν < 1)
      -- D4-LedgerC4 repairs (orchestrator addendum 04:22): (v) the bin universe is `wm`-separated
      (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
        K.wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
      -- (ii) every bump of the bin universe vanishes on the macro sphere `∂B(0, R)`
      (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
        f i ((0 : Space p.d) + R • u) = 0)
      -- (vi) the menu points lie in the open shell `R/4 < ρ < 4R` (for Corollary 12.12's `hfinae`)
      (hptS : ∀ R, 0 < R → ∀ q,
        (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
        (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R))
      (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (G : Set ℤ)
      (Lcap : ℝ)
      (ρ : ℝ)
      (Ex : ℝ → ℝ → Set (Distribution p.d))
      (hbadW : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) ≤ pUp / 48)
      (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (c7r4ProfAt p D E c ARev pRev b₂ σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) → ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => Fs ε R e b Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          -- R-D4(2): the four additive conjuncts
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i / 2)
          ∧ (L.gm = 4 ∧ L.wm = 2 * K.wm)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
              ω ∈ i11SpanEvent p D (Sel R e) Z (Fs ε R e b Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR K.Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
      -- R-D4(1): the ledger clause over the counted outputs' labels, event 3
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
        S18ScaleDensityAt θ (c7r4ProfAt p D E c ARev pRev b₂ σ) ε R →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
        let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (Fs ε R e b Z) ∈
          i11FullOutputEvent7 p D E (Sel R e) f U Z (Fs ε R e b Z) (cappedConstraint 0 R)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
            ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR (fun i => 4 * radR i) aD (assemblyQ b) (t18Cert D E zR radR Θ) K.Λ' (fun i => (Θ i).base.W))
        Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
          ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
          (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
          (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (fun Z => Fs ε R e b Z) c))
      : S18PairPredecessorDataRPdC7e p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂

open Classical in
/-- **The field `pairPredecessors` from the C7e record** (as `s18_asm5PairPredecessorField_of_pathMenusPdC7d`,
with `Gprof := c7r4ProfAt … b₂ σ` and `htransport := c7r4ProfAt_transport`). -/
theorem s18_asm5PairPredecessorField_of_pathMenusPdC7e (p : Parameters)
    (hspanM : S18SpanClauseNullMeas p)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC7e p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hAUp : 0 < AUp := hA₀.trans_le h1
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ :=
    hmenu D E hD hDpre hE hEpre c hc hprof AUp hAUp
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_geoMesh p D c AUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  refine ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b₂ hb1 hb2 hb3
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, Fs, hFs, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppA, K, Θ, hΘ, hCertM, aD, haD, haDK, -, -, -, -, -,
    Work, G, Lcap, ρ, Ex, hbadW, hEx, hlabCR, hlabLCV⟩ :=
    X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  have hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real
      (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
    intro ε hε R hR
    have h1 := hbadW ε hε R hR
    have h2 := hEx ε hε R hR
    calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R)
        ≤ (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) +
            (i11Law p).real (Ex ε R) := measureReal_union_le _ _
      _ ≤ pUp / 24 := by linarith
  exact
    i11_suppressionPredecessors_of_coresC7d p (s18GoodField_ae_of_balls p hB hD hDpre)
      (s18GoodField_ae_of_balls p hB hE hEpre) hD hDpre hE hEpre c hc hCdef hAUp h2 hc₀ hlow
      hup₀ hnd (pt₁ D c) (pt₂ D c) hpt₁ hpt₂ (U₁ D c) (U₂ D c) hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
      hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF (c7r4ProfAt p D E c ARev pRev b₂ σ) σ r k hk hθ hv₀ hv₀1 hα0 hα1
      hκ hγ hdecay hrk Fs hFs θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy
      hspanM zR radR hradR aD Θ K.Λ' hCertM hsuppA K
      (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) hbadL
      hlabCR hlabLCV b₂ (c7r4ProfAt_transport p D E c ARev pRev b₂ σ)

/-- **C7d gives C7e** (the narrower profile set is less dense, so C7e asks less). -/
theorem c7r4_recordC7e_of_C7d {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {AUp pUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ b₂ : ℝ} (hb : T18PDaRange p D E b₂)
    (X : S18PairPredecessorDataRPdC7d p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S18PairPredecessorDataRPdC7e p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂ := by
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, Fs, hFs, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppA, K, Θ, hΘ, hCertM, aD, haD, haDK, ν, hν, hsep, hvanR, hptS, Work, G, Lcap, ρ, Ex, hbadW, hEx, hlabCR, hlabLCV⟩ := X
  exact ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, Fs, hFs, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppA, K, Θ, hΘ, hCertM, aD, haD, haDK, ν, hν, hsep, hvanR, hptS, Work, G, Lcap, ρ, Ex, hbadW, hEx,
    fun Sel hSel ε hε R hR hd => hlabCR Sel hSel ε hε R hR
      (t18pda_scaleDensityAt_mono (c7r4ProfAt_sub σ hb) hd),
    fun Sel hSel ε hε R hR hd => hlabLCV Sel hSel ε hε R hR
      (t18pda_scaleDensityAt_mono (c7r4ProfAt_sub σ hb) hd)⟩

/-- **Field 4's C7e record data** (`T12F4RecordDataC7d` with the record C7e). -/
def T12F4RecordDataC7e (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
    ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
      pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
        S18MenuOutputG p D c AUp pUp (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
          (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ →
        ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
        S18PairPredecessorDataRPdC7e p D E c AUp pUp ARev pRev (t08gaPt₁ p D c) (t08gaPt₂ p D c)
          (t08gaU₁ p D c) (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-- **The field `pairPredecessors` from the C7e record data** (F6's repair). -/
theorem s18_asm5PairPredecessorField_of_recordDataC7e (p : Parameters) (hQ : 0 < Q p)
    (hspanM : S18SpanClauseNullMeas p) (h : T12F4RecordDataC7e p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_pathMenusPdC7e p hspanM
    (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
    (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
    (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) h

/-- **`T12F4RecordDataC7d → T12F4RecordDataC7e`**. -/
theorem c7r4_recordDataC7e_of_C7d (p : Parameters) (h : T12F4RecordDataC7d p) :
    T12F4RecordDataC7e p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    h D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  exact ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, fun Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3 =>
    c7r4_recordC7e_of_C7d ⟨hb1, hb2, hb3⟩ (X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3)⟩

end F6

/-! ## §30. F6: `hdensG` at C7e

At C7e the density hypothesis is on the record's own profile set `c7r4ProfAt … b₂ σ`. If that set lies in
the good levels `G` (the certificate part at `capLevels b₂ + σ` from O1C7F through
`c7r_marginal_oneShift`, the other parts at every level), then `θ > 1/4` gives `hdensG`. The record's
`σ` is O1C7F's shift minus one, because the per-label parts sit at level `j + 1`. -/

section F6b

/-- The window `scaleWin ε R` has at least one level for `0 < ε < 1/64`, `R > 0`. -/
theorem c7r4_window_one {ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 64) (hR : 0 < R) :
    1 ≤ (scaleWin ε R).ncard := by
  have hfin : (scaleWin ε R).Finite := by
    obtain ⟨n, -, hn2⟩ := exists_mem_Ico_zpow (mul_pos hε hR) (by norm_num : (1 : ℝ) < 64)
    obtain ⟨m, hm1, -⟩ := exists_mem_Ico_zpow (mul_pos (pow_pos hε 2) hR)
      (by norm_num : (1 : ℝ) < 64)
    refine (Set.finite_Icc m n).subset fun j hj => ⟨?_, ?_⟩
    · exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mp (hm1.trans hj.1)
    · have h := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mp (hj.2.trans_lt hn2)
      omega
  have hne : (scaleWin ε R).Nonempty := by
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (mul_pos hε hR) (by norm_num : (1 : ℝ) < 64)
    refine ⟨n, ?_, hn1⟩
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)] at hn2
    have h1 : ε ^ 2 * R ≤ ε * R / 64 := by nlinarith
    linarith
  exact (Set.ncard_pos hfin).mpr hne

/-- **Density passes to a superset of good levels** when `θ > 1/4` and the window is nonempty. -/
theorem c7r4_dense_of_sub {θ : ℝ} {Gp G : Set ℤ} {ε R : ℝ} (hsub : Gp ⊆ G) (hθ : 1 / 4 < θ)
    (hW : 1 ≤ (scaleWin ε R).ncard) (hd : S18ScaleDensityAt θ Gp ε R) :
    T18PDbMarginalDenseAt G ε R := by
  unfold T18PDbMarginalDenseAt
  unfold S18ScaleDensityAt at hd
  have hfin : (scaleWin ε R).Finite := Set.finite_of_ncard_pos (by omega)
  have h1 : ({j ∈ scaleWin ε R | j ∈ Gp} : Set ℤ).ncard ≤ (scaleWin ε R ∩ G).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, hsub hj.2⟩) (hfin.subset Set.inter_subset_left)
  have h2 : (({j ∈ scaleWin ε R | j ∈ Gp} : Set ℤ).ncard : ℝ) ≤ ((scaleWin ε R ∩ G).ncard : ℝ) := by
    exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ (scaleWin ε R).ncard := by exact_mod_cast hW
  nlinarith

/-- **`hdensG` at C7e**: if the record's profile set lies in the good levels, `θ > 1/4` and
`εMax₀ ≤ 1/64`, the field `hdensG` of `c7r4_hlabCR_of_parts` holds with `Gp := c7r4ProfAt … b₂ σ`. -/
theorem c7r4_hdensG_profAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (σ : ℤ)
    {θ εMax₀ : ℝ} {G : Set ℤ} (hS : c7r4ProfAt p D E c ARev pRev b₂ σ ⊆ G) (hθ : 1 / 4 < θ)
    (hεMax : εMax₀ ≤ 1 / 64) :
    ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      S18ScaleDensityAt θ (c7r4ProfAt p D E c ARev pRev b₂ σ) ε R → T18PDbMarginalDenseAt G ε R :=
  fun ε hε R hR hd => c7r4_dense_of_sub hS hθ (c7r4_window_one hε.1 (by linarith [hε.2]) hR) hd

/-- **One good level of the final predicate `t18WorkC7xLD`** from the six parts of `t18WorkC7x` at
`q₁/6` and a good level of `t18WorkC7` at `q₂`. -/
theorem c7r4_goodLevel_XLD (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (lat : ℤ → Space p.d → Space p.d) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (j : ℤ)
    (h6 : ∀ z : Space p.d,
      i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₁ / 6) ∧
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal (q₁ / 6) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₁ / 6) ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₁ / 6) ∧
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal (q₁ / 6) ∧
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal (q₁ / 6))
    (h7 : j ∈ t18pdbGoodLevels p q₂ (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j)) :
    j ∈ t18pdbGoodLevels p (q₁ + q₂)
      (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j) :=
  c7r4_goodLevel_and p hq₁ hq₂
    (c7r4_goodLevel_relocate p lat (c7r4_goodLevelX p D E c aH aO K Θ Cga M₀ hq₁ j h6)) h7

/-- **The certificate part at the record's own profile levels** (F6). O1C7Fb at the record's threshold
`b₂`, amplified by `c7r_marginal_oneShift` at `q`, gives a template family with all of O1C7Fb's
conjuncts and `P(¬ t18pdc3bWork Θ · z (j+1)) ≤ q` at every `j ∈ c7r4ProfAt … b₂ (σ − 1)` and every
centre `z`. So the record's shift is O1C7F's `σ` minus one. -/
theorem c7r4_certProfAt (p : Parameters) (hQ : 0 < Q p) (H : T18F4O1C7Fb p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ : ℝ) (hb₂ : T18PDaRange p D E b₂) (c₁ : ℝ) (hc₁ : 1 < c₁ * b₂) (K₀ : T18C7Consts)
    {q : ℝ} (hq : 0 < q) (σ₁ : ℤ) :
    ∃ σ : ℤ, σ₁ ≤ σ ∧
      ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
        (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
        (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        O1BoxAgreeC7 K K₀ ∧
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
        (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
        (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
          UL z J k = UL z J (k % N)) ∧
        ∀ j ∈ c7r4ProfAt p D E c ARev pRev b₂ (σ - 1), ∀ z : Space p.d,
          i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal q := by
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨η, hη, hS⟩ := c7r_marginal_oneShift p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    (ARev := ARev) hp0 hp1 hq
  obtain ⟨θa, r₀, ρ', v, hθa, -, -, -, hρ0, hρ1, H2⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨σ₀, hσ₀⟩ := hS ρ' hρ0 hρ1 b₂ θa hθa
  obtain ⟨σ, hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, hbd⟩ := H2 (max σ₁ σ₀)
  refine ⟨σ, le_trans (le_max_left _ _) hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, ?_⟩
  have hW : ∀ z J, NullMeasurableSet {h | t18pdc3bWork p D E Θ h (z + v J) J} (i11Law p) := by
    intro z J
    obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
    obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
    exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2) Θ
      (fun z' J' k => (hctr z' J' k).adm) (fun z' J' k => (hctr z' J' k).armAdm) (z + v J) J
  have hm := hσ₀ σ (le_trans (le_max_right _ _) hσ)
    (fun h z J => t18pdc3bWork p D E Θ h (z + v J) J) hW hbd
  intro j hj z
  have hj' : j + 1 - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂ := by
    have e : j - (σ - 1) = j + 1 - σ := by ring
    have hj2 : j - (σ - 1) ∈ t18pdaCapLevels p D E c ARev pRev b₂ := hj
    rw [e] at hj2
    exact hj2
  have h1 := hm (j + 1 - σ) hj' (z - v (j + 1))
  rw [show j + 1 - σ + σ = j + 1 by ring, sub_add_cancel] at h1
  exact h1

/-- **The record's profile set lies in the good levels of the final predicate** (F6 with F5): O1C7Fb at
the record's threshold gives the certificate part at `q₀/12` on `c7r4ProfAt … b₂ (σ − 1)`
(`c7r4_certProfAt`). The other five parts (the arm environment for every record agreeing with `K₀`,
the two lower crossings, the shell window, D3a's crossing) are assumed at `q₀/12` at every centre and
level. Then every such level is good for `t18WorkC7xLD` at `q₀`: half for `t18WorkC7xL` (six parts at
`q₀/12`), half for `t18WorkC7` (four parts at `q₀/8`). -/
theorem c7r4_profAt_goodXLD (p : Parameters) (hQ : 0 < Q p) (H : T18F4O1C7Fb p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ : ℝ) (hb₂ : T18PDaRange p D E b₂) (c₁ : ℝ) (hc₁ : 1 < c₁ * b₂) (K₀ : T18C7Consts)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (aH aO Cga : ℝ) (M₀ : ℕ)
    (henv : ∀ K : T18C7Consts, O1BoxAgreeC7 K K₀ → ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal (q₀ / 12))
    (hcr₁ : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 12))
    (hcr₂ : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 12))
    (hwin : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal (q₀ / 12))
    (hD3a : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal (q₀ / 12))
    (σ₁ : ℤ) :
    ∃ σ : ℤ, σ₁ ≤ σ ∧
      ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
        (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
        (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        O1BoxAgreeC7 K K₀ ∧
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
        (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
        (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
          UL z J k = UL z J (k % N)) ∧
        ∀ lat : ℤ → Space p.d → Space p.d,
          c7r4ProfAt p D E c ARev pRev b₂ (σ - 1) ⊆
            t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j) := by
  obtain ⟨σ, hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, hcert⟩ :=
    c7r4_certProfAt p hQ H hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
      (q := q₀ / 12) (by positivity) σ₁
  refine ⟨σ, hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, fun lat j hj => ?_⟩
  have e6 : q₀ / 2 / 6 = q₀ / 12 := by ring
  have e4 : q₀ / 12 ≤ q₀ / 2 / 4 := by linarith
  have h4 : ∀ {s : Set (Distribution p.d)}, i11Law p s ≤ ENNReal.ofReal (q₀ / 12) →
      i11Law p s ≤ ENNReal.ofReal (q₀ / 2 / 4) :=
    fun hs => hs.trans (ENNReal.ofReal_le_ofReal e4)
  have h7 : j ∈ t18pdbGoodLevels p (q₀ / 2) (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j) :=
    fun z => c7r_work_marginal_union p D E c aH aO K Θ z j (by positivity) (h4 (hcert j hj z))
      (h4 (henv K hagree z j)) (h4 (hcr₁ z j)) (h4 (hcr₂ z j))
  have hXLD := c7r4_goodLevel_XLD p D E c aH aO K Θ Cga M₀ lat (q₁ := q₀ / 2) (q₂ := q₀ / 2)
    (by positivity) (by positivity) j
    (fun z => by
      rw [e6]
      exact ⟨hcert j hj z, henv K hagree z j, hcr₁ z j, hcr₂ z j, hwin z j, hD3a z j⟩) h7
  rw [show q₀ / 2 + q₀ / 2 = q₀ by ring] at hXLD
  exact hXLD

/-- **The three crossing parts, uniformly** (for `c7r4_profAt_goodXLD`'s `hcr₁`, `hcr₂`, `hD3a`): one
charge `a > 0` such that every `aH, aO ≤ a` gives all three failure probabilities `≤ q` at every centre
and level (`T18F4CrossC7E` at shell ratios `1/2` and `4`, and `c7r4_crossD3a_marginal`). -/
theorem c7r4_cross_uniform (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc0 : ∀ r, 0 ≤ c r) (hc : I11RescalingProfile p E c) {q : ℝ} (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ aH aO : ℝ, aH ≤ a → aO ≤ a → ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal q ∧
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal q ∧
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal q := by
  obtain ⟨a₁, ha₁, H₁⟩ := c7r_crossE_of_bridge p (c7r_profileBridge_holds p) hQ hD hDpre hE hEpre c
    hc (1 / 2) (by norm_num) q hq
  obtain ⟨a₂, ha₂, H₂⟩ := c7r_crossE_of_bridge p (c7r_profileBridge_holds p) hQ hD hDpre hE hEpre c
    hc 4 (by norm_num) q hq
  obtain ⟨a₃, ha₃, H₃⟩ := c7r4_crossD3a_marginal p hQ hD hDpre hE hEpre c hc0 hc hq
  refine ⟨min a₁ (min a₂ a₃), lt_min ha₁ (lt_min ha₂ ha₃), fun aH aO hH hO z j => ⟨?_, ?_,
    H₃ aH (hH.trans ((min_le_right _ _).trans (min_le_right _ _))) z j⟩⟩
  · refine le_trans (measure_mono ?_) (H₁ ((64 : ℝ) ^ (j + 1)) (zpow_pos (by norm_num) _) z)
    intro h hh hcr
    apply hh
    intro x y hx hy
    have hx' : cubicalRadius (x - z) = 1 / 2 * (64 : ℝ) ^ (j + 1) := by rw [hx]; ring
    have hy' : cubicalRadius (y - z) = 2 * (1 / 2 * (64 : ℝ) ^ (j + 1)) := by rw [hy]; ring
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcr x y hx' hy')
    exact mul_le_mul_of_nonneg_right (hH.trans (min_le_left _ _))
      (mul_nonneg (hc0 _) (Real.exp_pos _).le)
  · refine le_trans (measure_mono ?_) (H₂ ((64 : ℝ) ^ (j + 1)) (zpow_pos (by norm_num) _) z)
    intro h hh hcr
    apply hh
    intro x y hx hy
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcr x y hx hy)
    exact mul_le_mul_of_nonneg_right (hO.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (mul_nonneg (hc0 _) (Real.exp_pos _).le)

/-- **The box record with the arm environment's constants** (`c7r_armEnv_marginal_E`'s order: `ℓp`
first, then `Hm₀, αm, ℓm₀`): `αm := αm`, `Hm := max Hm Hm₀`, `ℓm := min ℓm ℓm₀`; every other field kept
(in particular `a_f, b_f, ℓp`). -/
def c7r4AdjustEnv (K₀ : T18C7Consts) (Hm₀ αm ℓm₀ : ℝ) (hα0 : 0 < αm) (hα1 : αm ≤ 1)
    (hℓ0 : 0 < ℓm₀) (hℓp : ℓm₀ ≤ K₀.ℓp) : T18C7Consts :=
  { K₀ with
    Hm := max K₀.Hm Hm₀
    αm := αm
    ℓm := min K₀.ℓm ℓm₀
    h_mod := ⟨lt_max_of_lt_left K₀.h_mod.1, hα0, hα1, K₀.h_mod.2.2.2.1, K₀.h_mod.2.2.2.2⟩
    h_clk := ⟨lt_min K₀.h_clk.1 hℓ0, (min_le_right _ _).trans hℓp⟩
    h_nondeg := ⟨K₀.h_nondeg.1.trans (le_max_left _ _),
      (min_le_left _ _).trans (K₀.h_nondeg.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by rw [K₀.ρc_eq]; norm_num)))⟩ }

/-- **The arm environment for every record agreeing with an adjusted box record** (`henv` of
`c7r4_profAt_goodXLD`). Take the record `K₁` with `K₁.ℓp = ℓp`, `K₁.αm = αm`, `Hm₀ ≤ K₁.Hm`,
`K₁.ℓm ≤ ℓm₀` (e.g. `c7r4AdjustEnv K₀ …` followed by `o17locRaise` and `c7r4AdjustΛ`). -/
theorem c7r4_henv (p : Parameters) {D : Rule p} {c : ℝ → ℝ} {K₁ : T18C7Consts} {q₃ Hm₀ αm ℓm₀ ℓp : ℝ}
    (Henv : ∀ K : T18C7Consts, K.ℓp = ℓp → K.αm = αm → Hm₀ ≤ K.Hm → K.ℓm ≤ ℓm₀ →
      ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p {h | ¬ t18ArmEnvC7 p D c K z r h} ≤ ENNReal.ofReal q₃)
    (h1 : K₁.ℓp = ℓp) (h2 : K₁.αm = αm) (h3 : Hm₀ ≤ K₁.Hm) (h4 : K₁.ℓm ≤ ℓm₀) :
    ∀ K : T18C7Consts, O1BoxAgreeC7 K K₁ → ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal q₃ := by
  intro K hK z j
  obtain ⟨-, -, -, hHm, hαm, -, hℓm, hℓp, -⟩ := hK
  exact Henv K (hℓp.trans h1) (hαm.trans h2) (h3.trans hHm.symm.le) (hℓm.le.trans h4)
    ((64 : ℝ) ^ (j + 1)) (zpow_pos (by norm_num) _) z

/-- **The marginal side of C7e in the order of constants** (F6 with F5, P5's six-part budget). `Cga`
from `p`; for each `q₀ > 0` the shell threshold `M₀(q₀/12)`; for each pair `(D, E)` and profile `c`, one
crossing charge `a`; for each `ℓp > 0` the arm-environment constants `Hm₀, αm, ℓm₀`; then for every box
record `K₁` meeting them, O1C7Fb at `K₁` and the record's threshold gives the template family, and
the record's profile set `c7r4ProfAt … b₂ (σ − 1)` lies in the good levels of `t18WorkC7xLD` at `q₀`
for every charge pair `aH, aO ≤ a` and every site map. -/
theorem c7r4_marginal_order (p : Parameters) (hQ : 0 < Q p) (H : T18F4O1C7Fb p) :
    ∃ Cga : ℝ, 0 ≤ Cga ∧ ∀ q₀ : ℝ, 0 < q₀ → ∃ M₀ : ℕ,
      ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ a : ℝ, 0 < a ∧ ∀ ℓp : ℝ, 0 < ℓp → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧
        0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
        ∀ K₁ : T18C7Consts, K₁.ℓp = ℓp → K₁.αm = αm → Hm₀ ≤ K₁.Hm → K₁.ℓm ≤ ℓm₀ →
        ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 → ∀ b₂ : ℝ, T18PDaRange p D E b₂ →
        ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ aH aO : ℝ, aH ≤ a → aO ≤ a → ∀ σ₁ : ℤ,
        ∃ σ : ℤ, σ₁ ≤ σ ∧
          ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
            (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
            (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
            O1BoxAgreeC7 K K₁ ∧
            (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
            (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
            (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
            (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
              UL z J k = UL z J (k % N)) ∧
            ∀ lat : ℤ → Space p.d → Space p.d,
              c7r4ProfAt p D E c ARev pRev b₂ (σ - 1) ⊆
                t18pdbGoodLevels p q₀
                  (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j) := by
  obtain ⟨Cga, hCga, hM⟩ := o17loc_marginal_label p hQ
  refine ⟨Cga, hCga, fun q₀ hq₀ => ?_⟩
  have hq : 0 < q₀ / 12 := by positivity
  obtain ⟨M₀, hM₀⟩ := hM (q₀ / 12) hq
  refine ⟨M₀, fun {D E} hD hDpre hE hEpre c hc0 hc => ?_⟩
  obtain ⟨a, ha, hcross⟩ := c7r4_cross_uniform p hQ hD hDpre hE hEpre c hc0 hc hq
  refine ⟨a, ha, fun ℓp hℓp => ?_⟩
  obtain ⟨cD, hcD, Kc, hKc, hcomp⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨Hm₀, αm, ℓm₀, hHm₀, hα0, hα1, hℓ0, hℓp', Henv⟩ :=
    c7r_armEnv_marginal_E p hQ hD hDpre hcD hKc (fun r hr => (hcomp r hr).2) hℓp (q₀ / 12) hq
  refine ⟨Hm₀, αm, ℓm₀, hHm₀, hα0, hα1, hℓ0, hℓp', fun K₁ h1 h2 h3 h4 ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
    aH aO hH hO σ₁ => ?_⟩
  exact c7r4_profAt_goodXLD p hQ H hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₁ hq₀
    aH aO Cga M₀ (c7r4_henv p Henv h1 h2 h3 h4) (fun z j => (hcross aH aO hH hO z j).1)
    (fun z j => (hcross aH aO hH hO z j).2.1) (fun z j => hM₀ D hD hDpre z j)
    (fun z j => (hcross aH aO hH hO z j).2.2) σ₁

/-- **The composite box record** (P5's order): from the box record `K₀`, first the thresholds
(`c7r4Adjust`: `a' ≤ a''`, `rI ≤ rI''`, `ℓp := max ℓp ℓ''`), then the arm environment's constants at
that `ℓp` (`c7r4AdjustEnv`), then O17's raise (`o17locRaise`: `Hm ≥ Hr`, `βm ≤ βr`), then the span
raise (`c7r4AdjustΛ`: `Λ' ≥ Λs`). The box constants `a_f, b_f` (hence O4's `q₀`) and `wm` are kept. -/
def c7r4Box (K₀ : T18C7Consts) (a'' rI'' ℓ'' : ℝ) (ha : 0 < a'') (hr : 0 < rI'') (Hm₀ αm ℓm₀ : ℝ)
    (hα0 : 0 < αm) (hα1 : αm ≤ 1) (hℓ0 : 0 < ℓm₀) (hℓp : ℓm₀ ≤ max K₀.ℓp ℓ'') (Hr βr : ℝ)
    (hβ : 0 < βr) (Λs : ℝ) : T18C7Consts :=
  c7r4AdjustΛ (o17locRaise (c7r4AdjustEnv (c7r4Adjust K₀ a'' rI'' ℓ'' ha hr) Hm₀ αm ℓm₀ hα0 hα1 hℓ0
    hℓp) Hr βr hβ) Λs

/-- **The template record inherits the composite box record** (through `O1BoxAgreeC7`): every
condition P5 asks of `K`, and the arm environment's conditions (`c7r4_henv`) on the box record. -/
theorem c7r4Box_agree {K K₀ : T18C7Consts} {a'' rI'' ℓ'' : ℝ} {ha : 0 < a''} {hr : 0 < rI''}
    {Hm₀ αm ℓm₀ : ℝ} {hα0 : 0 < αm} {hα1 : αm ≤ 1} {hℓ0 : 0 < ℓm₀} {hℓp : ℓm₀ ≤ max K₀.ℓp ℓ''}
    {Hr βr : ℝ} {hβ : 0 < βr} {Λs : ℝ}
    (hag : O1BoxAgreeC7 K (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs)) :
    K.a_f = K₀.a_f ∧ K.b_f = K₀.b_f ∧ K.wm = K₀.wm ∧ K.a' ≤ a'' ∧ K.rI ≤ rI'' ∧ ℓ'' ≤ K.ℓp ∧
      Hr ≤ K.Hm ∧ K.βm ≤ βr ∧ Λs ≤ K.Λ' ∧
      (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs).ℓp = max K₀.ℓp ℓ'' ∧
      (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs).αm = αm ∧
      Hm₀ ≤ (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs).Hm ∧
      (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs).ℓm ≤ ℓm₀ := by
  obtain ⟨h1, h2, -, h4, -, h6, -, h8, h9, -, h11, h12, h13⟩ := hag
  refine ⟨h1, h2, h13, h9 ▸ min_le_right _ _, h11 ▸ min_le_right _ _, h8 ▸ le_max_right _ _,
    h4 ▸ le_max_right _ _, h6 ▸ min_le_right _ _, h12 ▸ le_max_right _ _, rfl, rfl,
    (le_max_right _ _).trans (le_max_left _ _), min_le_right _ _⟩

/-- **The counting constants** (P5: `κ`, then `α`, then `r`, then `k`). For `θ₀ > 0` and `0 < κ ≤ 1`:
`α := (2d + κθ₀/2)/(2d + κθ₀)` makes the exponent `γ = ακθ₀ − 2d(1−α) = κθ₀/2 > 0` (`hγ`); then
`r := ⌊max 0 (2K₀(B₀+1))/γ⌋₊ + 1` gives `hdecay`, `k := ⌈r/κ⌉₊` gives the builder's `r ≤ κk`, and
`κ ≤ 1` gives `hrk`. -/
theorem c7r4_counting (d : ℕ) {θ₀ κ K₀ B₀ : ℝ} (hθ₀ : 0 < θ₀) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α) ∧
      ∃ r k : ℕ, 1 ≤ k ∧ 0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1) ∧
        (r : ℝ) ≤ κ * k ∧ ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = κ * θ₀ := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ mul_pos hκ0 hθ₀
  have hden : 0 < 2 * (d : ℝ) + x := by positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (2 * (d : ℝ) + x / 2) / (2 * d + x) := ⟨_, rfl⟩
  have hαx : α * (2 * (d : ℝ) + x) = 2 * d + x / 2 := by rw [hα]; exact div_mul_cancel₀ _ hden.ne'
  have hγ : α * κ * θ₀ - 2 * (d : ℝ) * (1 - α) = x / 2 := by
    have e : α * κ * θ₀ = α * x := by rw [hx]; ring
    linear_combination e + hαx
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one hden]; linarith
  refine ⟨α, hα0, hα1, by rw [hγ]; positivity, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 0 (2 * K₀ * (B₀ + 1)) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ le_max_left _ _
  have hTK : 2 * K₀ * (B₀ + 1) ≤ T := hT ▸ le_max_right _ _
  refine ⟨⌊T / (x / 2)⌋₊ + 1, ⌈((⌊T / (x / 2)⌋₊ + 1 : ℕ) : ℝ) / κ⌉₊, ?_, ?_, ?_, ?_⟩
  · apply Nat.one_le_iff_ne_zero.mpr
    apply (Nat.ceil_pos.mpr _).ne'
    positivity
  · rw [hγ]
    have h1 := Nat.lt_floor_add_one (T / (x / 2))
    have h2 : (x / 2) * (T / (x / 2)) = T := mul_div_cancel₀ _ (by positivity)
    have h3 : (x / 2) * (T / (x / 2)) < (x / 2) * (((⌊T / (x / 2)⌋₊ + 1 : ℕ) : ℝ)) := by
      push_cast
      exact mul_lt_mul_of_pos_left h1 (by positivity)
    linarith
  · have h1 := Nat.le_ceil (((⌊T / (x / 2)⌋₊ + 1 : ℕ) : ℝ) / κ)
    have h2 : κ * ((((⌊T / (x / 2)⌋₊ + 1 : ℕ) : ℝ)) / κ) = (((⌊T / (x / 2)⌋₊ + 1 : ℕ) : ℝ)) :=
      mul_div_cancel₀ _ hκ0.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hκ0.le
    linarith
  · intro m _
    apply Nat.ceil_le.mpr
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

/-- **O11's smallness `_hsmall` for small `ε`** (P5, `hspanE := t18F4_o12C7A (t18F4_o11C7pc …)`):
`ε < 1`, the meso depth `c7Nν ε ν ≥ 2` (from `ε < 64^{-1/ν}`), and
`64^{3(B₀+2)/(1−ν)} ε² e^{ξ fb}(AUp + 2η_ε) ≤ 1/2` (from `η_ε ≤ 1/(8C)` and `ε < 1/(2A+1)`). -/
theorem c7r4_hsmall (ξ : ℝ) {ν B₀ C AUp fb : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (hB₀ : 0 ≤ B₀)
    (hC : 0 < C) (hAUp : 0 ≤ AUp) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ ε ∈ Ioo 0 ε₀, ε < 1 ∧ 2 ≤ c7Nν ε ν ∧
      (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (2 : ℝ) *
        (Real.exp (ξ * fb) * (AUp + 2 * s18RecEta B₀ C ε)) ≤ 1 / 2 := by
  have hν1' : 0 < 1 - ν := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) *
      (Real.exp (ξ * fb) * (AUp + 1 / (4 * C))) := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  refine ⟨min (1 / 2) (min ((64 : ℝ) ^ (-(1 / ν))) (1 / (2 * A + 1))), by positivity,
    min_le_left _ _, ?_⟩
  rintro ε ⟨hε0, hε⟩
  have hε1 : ε < 1 / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hεν : ε < (64 : ℝ) ^ (-(1 / ν)) :=
    lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
  have hεA : ε < 1 / (2 * A + 1) :=
    lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨by linarith, ?_, ?_⟩
  · unfold c7Nν
    have hlog : Real.logb 64 ε < -(1 / ν) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) hε0).mpr hεν
    have h1 : ((1 : ℕ) : ℝ) < ν * Real.logb 64 ε⁻¹ := by
      rw [Real.logb_inv]
      have h2 : 1 / ν < -Real.logb 64 ε := by linarith
      have h3 : ν * (1 / ν) = 1 := by field_simp
      have h4 := mul_lt_mul_of_pos_left h2 hν
      push_cast
      linarith
    have := Nat.lt_ceil.mpr h1
    omega
  · have hηpos : 0 ≤ s18RecEta B₀ C ε := le_max_right _ _
    have hη : 2 * s18RecEta B₀ C ε ≤ 1 / (4 * C) := by
      unfold s18RecEta
      have hpow : ε ^ (B₀ + 1) ≤ 1 := Real.rpow_le_one hε0.le (by linarith) (by linarith)
      have h8 : ε ^ (B₀ + 1) / (8 * C) ≤ 1 / (8 * C) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      have e : 2 * (1 / (8 * C)) = 1 / (4 * C) := by field_simp; ring
      have h0 : (0 : ℝ) ≤ 1 / (4 * C) := by positivity
      rcases le_total (ε ^ (B₀ + 1) / (8 * C)) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hsq : ε ^ (2 : ℝ) ≤ ε := by
      rw [Real.rpow_two]
      nlinarith
    have hsq0 : 0 ≤ ε ^ (2 : ℝ) := Real.rpow_nonneg hε0.le _
    have h64 : 0 < (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) := by positivity
    have hE : Real.exp (ξ * fb) * (AUp + 2 * s18RecEta B₀ C ε) ≤
        Real.exp (ξ * fb) * (AUp + 1 / (4 * C)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hE0 : 0 ≤ Real.exp (ξ * fb) * (AUp + 2 * s18RecEta B₀ C ε) := by positivity
    calc (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (2 : ℝ) *
          (Real.exp (ξ * fb) * (AUp + 2 * s18RecEta B₀ C ε))
        ≤ (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε *
          (Real.exp (ξ * fb) * (AUp + 1 / (4 * C))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq h64.le) hE hE0 (by positivity)
      _ = A * ε := by rw [hAdef]; ring
      _ ≤ A * (1 / (2 * A + 1)) := mul_le_mul_of_nonneg_left hεA.le hA.le
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith

/-- **The macro member at the record's profile** (O15 at `D`'s profile, moved by the bridge): for each
`pUp > 0` a charge `ℓ > 0` with `P(t18ExMac D c ℓ R) ≤ pUp/336` at every `R`. -/
theorem c7r4_mac_E (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {pUp : ℝ} (hpUp : 0 < pUp) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R → (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 336 := by
  obtain ⟨cD, hcD, Kc, hKc, hcomp⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc
  obtain ⟨ℓ', hℓ', H⟩ := o15ex_o15 p hQ hD hDpre cD hcD (192 * pUp / 336) (by positivity)
  refine ⟨ℓ' / Kc, div_pos hℓ' hKc0, fun R hR => ?_⟩
  have hsub : t18ExMac p D c (ℓ' / Kc) R ⊆ t18ExMac p D cD ℓ' R := by
    intro h hh hall
    apply hh
    intro a b ha hb
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hall a b ha hb)
    have hu := c7r_unit_le (p := p) (hcomp R hR).2 (0 : Space p.d) h
    have e : ℓ' / Kc * (Kc * i11RawUnit p cD R 0 h) = ℓ' * i11RawUnit p cD R 0 h := by
      field_simp
    calc ℓ' / Kc * i11RawUnit p c R 0 h ≤ ℓ' / Kc * (Kc * i11RawUnit p cD R 0 h) :=
          mul_le_mul_of_nonneg_left hu (div_pos hℓ' hKc0).le
      _ = ℓ' * i11RawUnit p cD R 0 h := e
  calc (i11Law p).real (t18ExMac p D c (ℓ' / Kc) R) ≤ (i11Law p).real (t18ExMac p D cD ℓ' R) :=
        measureReal_mono hsub
    _ ≤ 192 * pUp / 336 / 192 := H R hR
    _ = pUp / 336 := by ring

/-- **`hEx` for the seven-member `Ex` in the order of constants** (P5's member bounds; C7d and C7e have
the same `Ex`). Given O10's shell bound (`t18o10_shellDensityL_R_two`'s tail, constants `Cs, bs, r₁, θs,
k₀` fixed first) and `θ₀ > 0` (from them, `c7r4_deep_ceiling`): EscG's `ν₀(θ₀)`; for `ν < ν₀` the
O9-ν/O9-PC threshold `εc₀`; for `εc ≤ εc₀` the chain and O9-PC constants `AHν, AHpc`; for `mE, pUp` the
macro charge `ℓ` and the shell depth `N₀`; for a macro depth `N₁ ≥ N₀` and deep/meso depths that are
eventually `≥ N₀`, an `ε₀` below which `c7r4ExD` (macro; shells at `(N₁, N₂ ε)`; chain and O9-PC at
`c7Nν ε ν`; unit floor at `B₀ = t18pdc3cB0 p`; EscG at `2mE`; meso shells at `Nm ε`) has probability
`≤ pUp/48` at every `R`. -/
theorem c7r4_hExD_order (p : Parameters) (hQ : 0 < Q p) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {Cs bs r₁ θs : ℝ} {k₀ : ℕ}
    (Hsh : ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₀ ≤ N₂ →
      ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R : ℝ, 0 < R →
        i11Law p {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
          ⌈θs * N₁⌉₊ - k₀ ≤ ((Finset.range N₁).filter
            (fun k => t18sdShellGood (E' h).toExtMetric (cappedConstraint 0 R) Cs bs (r₁ * R) 1 w
              k)).card ∧
          ⌈θs * N₂⌉₊ - k₀ ≤ ((Finset.range N₂).filter
            (fun k => t18sdShellGood (E' h).toExtMetric (cappedConstraint 0 R) Cs bs (r₁ * R) 1 w
              k)).card} ≤ ENNReal.ofReal q) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1 ∧ ∀ {D E : Rule p}, Canonical p D → PreStrong p D →
      Canonical p E → PreStrong p E → ∀ c : ℝ → ℝ, I11RescalingProfile p E c →
      ∀ ν : ℝ, 0 < ν → ν < ν₀ →
      ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHν AHpc : ℝ, 0 ≤ AHν ∧ 0 ≤ AHpc ∧
      ∀ mE pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ N₀ : ℕ, ∀ N₁ : ℕ, N₀ ≤ N₁ →
      ∀ N₂ Nm : ℝ → ℕ, (∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε ∈ Ioo 0 ε₂, N₀ ≤ N₂ ε ∧ N₀ ≤ Nm ε) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀) (⌈θs * N₂ ε⌉₊ - k₀) N₁
          (N₂ ε) (⌈θs * Nm ε⌉₊ - k₀) (Nm ε) εc AHν AHpc (c7Nν ε ν) (t18pdc3cB0 p) ν θ₀ mE ε R) ≤
          pUp / 48 := by
  obtain ⟨ν₀, hν₀, hν₀1, HG⟩ := c7r4_hEx_escG p hQ hθ₀
  refine ⟨ν₀, hν₀, hν₀1, fun {D E} hD hDpre hE hEpre c hc ν hν hνν => ?_⟩
  have hν1 : ν < 1 := lt_of_lt_of_le hνν hν₀1
  obtain ⟨εc₁, hεc₁, HC⟩ := c7r2_chainBoundNu_E p (o9nu_holds p) hQ hD hDpre hE hEpre hc hν hν1
  obtain ⟨εc₂, hεc₂, HP⟩ := o9pc_holds_E p hQ hD hDpre hE hEpre hc 1 hν
  refine ⟨min εc₁ εc₂, lt_min hεc₁ hεc₂, fun εc hεc hεcm => ?_⟩
  obtain ⟨AHν, hAHν, HC⟩ := HC εc hεc (hεcm.trans (min_le_left _ _))
  obtain ⟨AHpc, hAHpc, HP⟩ := HP εc hεc (hεcm.trans (min_le_right _ _))
  refine ⟨AHν, AHpc, hAHν, hAHpc, fun mE pUp hpUp => ?_⟩
  have hq : 0 < pUp / 336 := by positivity
  obtain ⟨ℓ, hℓ, HM⟩ := c7r4_mac_E p hQ hD hDpre hE hEpre hc hpUp
  obtain ⟨N₀, HS⟩ := Hsh (pUp / 336) hq
  refine ⟨ℓ, hℓ, N₀, fun N₁ hN₁ N₂ Nm ⟨ε₂, hε₂, hN₂⟩ => ?_⟩
  obtain ⟨εa, hεa, HC⟩ := HC (192 * pUp / 336) (by positivity)
  obtain ⟨εb, hεb, HP⟩ := HP (192 * pUp / 336) (by positivity)
  obtain ⟨εd, hεd, HL⟩ := t18pdc3c_hlo_event_real_of_pos p hQ hE hc (pUp / 336) hq
  obtain ⟨εe, hεe, HE⟩ := HG hD hDpre hE hEpre c hc ν hν hνν mE (288 * pUp / 336) (by positivity)
  refine ⟨min (min ε₂ εa) (min εb (min εd εe)), by positivity, fun ε hε R hR => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have h2 : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have ha : ε < εa := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hb : ε < εb := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hd : ε < εd := lt_of_lt_of_le hεlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he : ε < εe := lt_of_lt_of_le hεlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hN₂ε, hNmε⟩ := hN₂ ε ⟨hε0, h2⟩
  have hreal : ∀ {s : Set (Distribution p.d)}, i11Law p s ≤ ENNReal.ofReal (pUp / 336) →
      (i11Law p).real s ≤ pUp / 336 := fun h => by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hq.le h
  refine c7r4ExD_real_le p D c ℓ Cs bs (r₁ * R) 1 _ _ N₁ (N₂ ε) _ (Nm ε) εc AHν AHpc (c7Nν ε ν)
    (t18pdc3cB0 p) ν θ₀ mE ε R pUp (HM R hR) (hreal (HS N₁ (N₂ ε) hN₁ hN₂ε D hD hDpre R hR))
    ?_ ?_ ?_ ?_ (hreal (HS (Nm ε) (Nm ε) hNmε hNmε D hD hDpre R hR))
  · have := HC ε ⟨hε0, ha⟩ R hR
    linarith
  · exact HL ε hε0 hd R hR
  · have := HP ε ⟨hε0, hb⟩ R hR
    linarith
  · have := HE ε ⟨hε0, he⟩ R hR
    linarith

/-- **O11's condition on `εc`** can be met below any O9 threshold: `εc := min εc₀ 64^{-(B₀+2)/(1−ν)}`. -/
theorem c7r4_epsc_choice (B₀ ν : ℝ) {εc₀ : ℝ} (hεc₀ : 0 < εc₀) :
    ∃ εc : ℝ, 0 < εc ∧ εc ≤ εc₀ ∧ εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))) := by
  have h64 : 0 < (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))) := by positivity
  refine ⟨min εc₀ ((64 : ℝ) ^ (-((B₀ + 2) / (1 - ν)))), lt_min hεc₀ h64, min_le_left _ _, ?_⟩
  have hpos : 0 < min εc₀ ((64 : ℝ) ^ (-((B₀ + 2) / (1 - ν)))) := lt_min hεc₀ h64
  exact (div_le_self hpos.le (by linarith)).trans (min_le_right _ _)

/-- **`hterm`'s condition from O11's**: `εc/(1+εc) ≤ 64^{-(B₀+2)/(1−ν)}` gives
`B₀ < (1 − ν) log((1+εc)/εc) / log 64` (the input of `c7r4_hterm_small`). -/
theorem c7r4_hterm_cond {B₀ ν εc : ℝ} (hν1 : ν < 1) (hεc : 0 < εc)
    (hD : εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν)))) :
    B₀ < (1 - ν) * Real.log ((1 + εc) / εc) / Real.log 64 := by
  have hl : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have h1 : Real.log (εc / (1 + εc)) ≤ -((B₀ + 2) / (1 - ν)) * Real.log 64 := by
    have := Real.log_le_log (by positivity) hD
    rwa [Real.log_rpow (by norm_num)] at this
  have h2 : Real.log ((1 + εc) / εc) = -Real.log (εc / (1 + εc)) := by
    rw [← Real.log_inv, inv_div]
  have h3 : (1 - ν) * ((B₀ + 2) / (1 - ν)) = B₀ + 2 :=
    mul_div_cancel₀ _ (by linarith : (1 - ν) ≠ 0)
  have h4 : (1 - ν) * ((B₀ + 2) / (1 - ν) * Real.log 64) ≤
      (1 - ν) * -Real.log (εc / (1 + εc)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [lt_div_iff₀ hl, h2]
  calc B₀ * Real.log 64 < (B₀ + 2) * Real.log 64 := by nlinarith
    _ = (1 - ν) * ((B₀ + 2) / (1 - ν) * Real.log 64) := by rw [← mul_assoc, h3]
    _ ≤ (1 - ν) * -Real.log (εc / (1 + εc)) := h4

/-- The builder's meso shell depth is the deep depth at `ε^ν`: `c7N₂ bw r₁ ε ν = c7r4DeepN bw (2r₁/11) ε^ν`. -/
theorem c7r4_c7N₂_eq_deep (bw r₁ ε ν : ℝ) : c7N₂ bw r₁ ε ν = c7r4DeepN bw (2 * r₁ / 11) (ε ^ ν) := by
  unfold c7N₂ c7r4DeepN
  congr 2
  ring

/-- **The meso ceiling** (§17's `hsmallNm`, with `t18pdc3c_smallness`): at the builder's meso depth
`N ε := c7N₂ bw r₁ ε ν` and `n ε := ⌈θs·N ε⌉₊ − k₀`, the term `(Cw/(1+Cw))^{n ε}·Lcap` is `≤ ε^γ` for a
rate `γ > 0` and small `ε` (`c7r4_deep_ceiling` at `ε^ν`). -/
theorem c7r4_meso_ceiling {Cw bw r₁ θs Lcap ν : ℝ} (k₀ : ℕ) (hCw : 0 < Cw) (hbw : 1 < bw)
    (hr₁ : 0 < r₁) (hθs : 0 < θs) (hLcap : 0 < Lcap) (hν : 0 < ν) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      (Cw / (1 + Cw)) ^ (⌈θs * c7N₂ bw r₁ ε ν⌉₊ - k₀) * Lcap ≤ 1 * ε ^ γ := by
  obtain ⟨θ', hθ', ε₀', hε₀', H⟩ := c7r4_deep_ceiling (C := Cw) (b := bw) (r₁ := 2 * r₁ / 11)
    (θs := θs) (Lcap := Lcap) (aH := 1) k₀ hCw hbw (by positivity) hθs hLcap one_pos
  refine ⟨ν * θ', mul_pos hν hθ', ε₀' ^ (1 / ν), Real.rpow_pos_of_pos hε₀' _, ?_⟩
  rintro ε ⟨hε0, hε⟩
  have hεν0 : 0 < ε ^ ν := Real.rpow_pos_of_pos hε0 ν
  have hεν : ε ^ ν < ε₀' := by
    have h1 : ε ^ ν < (ε₀' ^ (1 / ν)) ^ ν := Real.rpow_lt_rpow hε0.le hε hν
    rwa [← Real.rpow_mul hε₀'.le, one_div_mul_cancel hν.ne', Real.rpow_one] at h1
  have h2 := (H (ε ^ ν) ⟨hεν0, hεν⟩).2
  rw [c7r4_c7N₂_eq_deep, ← Real.rpow_mul hε0.le] at *
  exact h2

end F6b

/-! ## §32. The real assembly: the revision-4 list gives the record C7e and field 4

`o16c7e_holds`: from the list `T18F4ObligationsC7d` (only field: Lemma 13.28's certificate input) and
`0 < Q p`, the record data `T12F4RecordDataC7e` — selection through O4 on the combined local predicate
`t18WorkC7xLD` (`c7r4_hbadWLD`), `hEx` with the EscG member at `pUp/288` (`c7r4_hExD_order`), the record
C7e (F6: profile levels per threshold, `c7r4ProfAt`), the H-builder (`o16c7_o13c7bVH_holds`) and O11's
span event (`t18F4_o11C7pc`). Order of constants: the box `c7r4K0` → `q₀` → `Cga, M₀` → `(D, E, c)` →
`aX, AH₀` → menus, `b₂` → `C, c₁` → `θ₀ > 0` → `ν < ν₀(p, θ₀)` → `εc` → `Λs` → `ℓ, N₁, ρ` → the arm
constants → `K₁` → O1C7Fb at `K₁` → lattice, `H₀, κ` → `r, k` → `v₀` → `εMax₀`.
`o16c7e_field`: field 4 (`S01.ASM5PairPredecessorField`) from the list. -/

section F7

/-- A concrete C7 box record (all invariants hold with `a_f = 1/4`, `b_f = wm = 8`). -/
def c7r4K0 : T18C7Consts where
  a_f := 1 / 4
  b_f := 8
  ρc := 2
  Hm := 2
  αm := 1
  βm := 1
  ℓm := 1
  ℓp := 1
  a' := 1
  b' := 1
  A' := 1
  rI := 1
  rG := 1
  Λ' := 1
  wm := 8
  h_af := by norm_num
  h_band := by norm_num
  h_mod := by norm_num
  h_clk := by norm_num
  h_nondeg := by norm_num
  h_thr := by norm_num
  h_span := by norm_num
  h_wm := by norm_num

/-- The deep depth grows: below `r₁/(2b^M)` it is at least `M`. -/
theorem c7r4_deepN_large {b r₁ : ℝ} (hb : 1 < b) (hr₁ : 0 < r₁) (M : ℕ) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε ∈ Ioo 0 ε₂, M ≤ c7r4DeepN b r₁ ε := by
  have hbM : 0 < b ^ M := pow_pos (by linarith) M
  refine ⟨r₁ / (2 * b ^ M), by positivity, ?_⟩
  rintro ε ⟨hε0, hε⟩
  unfold c7r4DeepN
  apply Nat.le_floor
  have h1 : b ^ M ≤ r₁ / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hε
    nlinarith
  rw [Real.le_logb_iff_rpow_le hb (by positivity), Real.rpow_natCast]
  exact h1

/-- The meso depth grows: `c7N₂ bw r₁ ε ν ≥ M` for small `ε`. -/
theorem c7r4_mesoN_large {b r₁ ν : ℝ} (hb : 1 < b) (hr₁ : 0 < r₁) (hν : 0 < ν) (M : ℕ) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε ∈ Ioo 0 ε₂, M ≤ c7N₂ b r₁ ε ν := by
  obtain ⟨ε₂, hε₂, H⟩ := c7r4_deepN_large hb (by positivity : 0 < 2 * r₁ / 11) M
  refine ⟨ε₂ ^ (1 / ν), Real.rpow_pos_of_pos hε₂ _, ?_⟩
  rintro ε ⟨hε0, hε⟩
  have hεν : ε ^ ν < ε₂ := by
    have h1 : ε ^ ν < (ε₂ ^ (1 / ν)) ^ ν := Real.rpow_lt_rpow hε0.le hε hν
    rwa [← Real.rpow_mul hε₂.le, one_div_mul_cancel hν.ne', Real.rpow_one] at h1
  rw [c7r4_c7N₂_eq_deep]
  exact H (ε ^ ν) ⟨Real.rpow_pos_of_pos hε0 ν, hεν⟩

/-- **The macro shell count for §17's `hocc`**: a depth `N₃` above which
`(Cs/(1+Cs))^{⌈θs N⌉₊ − k₀}·Lcap < ℓ/4`. -/
theorem c7r4_occ_choice {Cs Lcap ℓ θs : ℝ} (k₀ : ℕ) (hCs : 0 < Cs) (hθs : 0 < θs) (hℓ : 0 < ℓ)
    (hLcap : 0 ≤ Lcap) :
    ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N → (Cs / (1 + Cs)) ^ (⌈θs * N⌉₊ - k₀) * Lcap < ℓ / 4 := by
  have hx0 : 0 < Cs / (1 + Cs) := by positivity
  have hx1 : Cs / (1 + Cs) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ℓ / 4 / (Lcap + 1)) hx1
  refine ⟨⌈((n + k₀ : ℕ) : ℝ) / θs⌉₊, fun N hN => ?_⟩
  have h1 : ((n + k₀ : ℕ) : ℝ) ≤ θs * N := by
    have := Nat.ceil_le.mp hN
    rw [div_le_iff₀ hθs] at this
    linarith
  have h2 : n + k₀ ≤ ⌈θs * N⌉₊ := by
    have := Nat.le_ceil (θs * N)
    exact_mod_cast h1.trans this
  have h3 : n ≤ ⌈θs * N⌉₊ - k₀ := by omega
  have h4 : (Cs / (1 + Cs)) ^ (⌈θs * N⌉₊ - k₀) ≤ (Cs / (1 + Cs)) ^ n :=
    pow_le_pow_of_le_one hx0.le hx1.le h3
  have h5 : (Cs / (1 + Cs)) ^ n * (Lcap + 1) < ℓ / 4 := by
    rwa [lt_div_iff₀ (by linarith)] at hn
  have h6 : 0 ≤ (Cs / (1 + Cs)) ^ n := by positivity
  calc (Cs / (1 + Cs)) ^ (⌈θs * N⌉₊ - k₀) * Lcap ≤ (Cs / (1 + Cs)) ^ n * Lcap :=
        mul_le_mul_of_nonneg_right h4 hLcap
    _ ≤ (Cs / (1 + Cs)) ^ n * (Lcap + 1) := by nlinarith
    _ < ℓ / 4 := h5


/-- §17's level gap `3 ≤ (1 − ν) log₆₄ ε⁻¹` below `64^{-3/(1−ν)}`. -/
theorem c7r4_gap_small {ν : ℝ} (hν1 : ν < 1) {ε : ℝ} (hε : 0 < ε)
    (hεs : ε ≤ (64 : ℝ) ^ (-(3 / (1 - ν)))) : 3 ≤ (1 - ν) * Real.logb 64 ε⁻¹ := by
  have h1 : Real.logb 64 ε ≤ -(3 / (1 - ν)) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hε).mpr hεs
  rw [Real.logb_inv]
  have h2 : 3 / (1 - ν) ≤ -Real.logb 64 ε := by linarith
  have h3 : (1 - ν) * (3 / (1 - ν)) = 3 := mul_div_cancel₀ _ (by linarith : (1 - ν) ≠ 0)
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - ν)
  linarith

/-- The record's `hεsmall` below an explicit threshold. -/
theorem c7r4_recSmall {B₀ C AUp δ₀ : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 < C) (hAUp : 0 < AUp)
    (hδ₀ : 0 < δ₀) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ ε ∈ Ioo 0 e,
      ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp := by
  refine ⟨min 1 (min (8 * C * δ₀) (C * AUp)), by positivity, min_le_left _ _, ?_⟩
  rintro ε ⟨hε0, hε⟩
  have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε (min_le_left _ _)).le
  have hpow : ε ^ (B₀ + 1) ≤ ε := by
    have := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith : (1 : ℝ) ≤ B₀ + 1)
    rwa [Real.rpow_one] at this
  have h1 : ε < 8 * C * δ₀ := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : ε < C * AUp := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, by linarith⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith


/-- Cubical balls are bounded. -/
theorem c7r4_cball_bounded {d : ℕ} (z : Space d) (r : ℝ) : Bornology.IsBounded (s18CBall z r) := by
  refine (Metric.isBounded_closedBall (x := z) (r := Real.sqrt d * r)).subset (fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_sqrt_mul_cubicalRadius _).trans
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))


/-- `2η_ε ≤ 1/(4C)` for `0 < ε ≤ 1`. -/
theorem c7r4_eta_le {B₀ C ε : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 * s18RecEta B₀ C ε ≤ 1 / (4 * C) := by
  unfold s18RecEta
  have hpow : ε ^ (B₀ + 1) ≤ 1 := Real.rpow_le_one hε.le hε1 (by linarith)
  have h8 : ε ^ (B₀ + 1) / (8 * C) ≤ 1 / (8 * C) := div_le_div_of_nonneg_right hpow (by positivity)
  have e : 2 * (1 / (8 * C)) = 1 / (4 * C) := by field_simp; ring
  have h0 : (0 : ℝ) ≤ 1 / (4 * C) := by positivity
  rcases le_total (ε ^ (B₀ + 1) / (8 * C)) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- `11 ε^ν ≤ r₁` below `(r₁/11)^{1/ν}`. -/
theorem c7r4_eleven {r₁ ν ε : ℝ} (hr₁ : 0 < r₁) (hν : 0 < ν) (hε : 0 ≤ ε)
    (hεs : ε ≤ (r₁ / 11) ^ (1 / ν)) : 11 * ε ^ ν ≤ r₁ := by
  have h1 : ε ^ ν ≤ ((r₁ / 11) ^ (1 / ν)) ^ ν := Real.rpow_le_rpow hε hεs hν.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.ne', Real.rpow_one] at h1
  linarith

/-- Monotonicity of §17's `hsmallN` expression in the shell term. -/
theorem c7r4_smallN_mono {X Y a m y L v : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hL : 0 ≤ L) (hXY : X ≤ Y)
    (h : (2 * Y / a * m + y) * L ≤ v) : (2 * X / a * m + y) * L ≤ v := by
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_right _ hL
  have : 2 * X / a * m ≤ 2 * Y / a * m :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ha.le) hm
  linarith

open Classical in
/-- **O16C7e, the real assembly into the C7e record** (draft). -/
theorem o16c7e_holds (p : Parameters) (hQ : 0 < Q p) (hO : T18F4ObligationsC7d p) :
    T12F4RecordDataC7e p := by
  have H := hO.o1Fb
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) (i11_two_le_dim p)
  -- the box record and O4's `q₀`
  obtain ⟨q₀, hq₀, Hbad⟩ := c7r4_hbadWLD p hQ c7r4K0
  -- O10's shells
  obtain ⟨Cs, bs, r₁, θs, k₀, hCs, hbs, hr₁, hbr₁, hθs, -, Hsh⟩ := t18o10_shellDensityL_R_two p hQ
  -- the marginal side
  obtain ⟨Cga, hCga, HM⟩ := c7r4_marginal_order p hQ H
  obtain ⟨M₀, HM⟩ := HM q₀ hq₀
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hcpos : ∀ R, 0 < R → 0 < c R := fun R hR => (hprof R hR).1
  obtain ⟨aX, haX, Hℓp⟩ := HM hD hDpre hE hEpre c hc hprof
  obtain ⟨AH₀, hAH₀, Hbad⟩ := Hbad D E hD hDpre hE hEpre c hc hprof
  refine ⟨max A₀ AH₀, p₀, A₀, min p₀ 1, le_max_left _ _, hp₀, le_rfl, le_rfl, lt_min hp₀ one_pos,
    min_le_left _ _, ?_⟩
  intro Wm₁ Wm₂ Cm Km δ₀ hM b₂ hb1 hb2 hb3
  have hAUp : 0 < max A₀ AH₀ := lt_of_lt_of_le hA₀ (le_max_left _ _)
  -- `C = i11Upper p D E > 0` and `c₁`
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ)
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  obtain ⟨hcposC, hcC, -, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hC : 0 < i11Upper p D E := lt_of_lt_of_le hcposC hcC
  have hb₂ : 0 < b₂ := lt_trans (inv_pos.mpr hC) hb1
  have hCb : 1 < i11Upper p D E * b₂ := by
    have := mul_lt_mul_of_pos_left hb1 hC
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have hbinv : b₂⁻¹ < i11Upper p D E := by
    rw [inv_lt_iff_one_lt_mul₀ hb₂]; linarith
  obtain ⟨c₁, hc₁d⟩ : ∃ c₁ : ℝ, c₁ = (b₂⁻¹ + i11Upper p D E) / 2 := ⟨_, rfl⟩
  have hc₁C : c₁ < i11Upper p D E := by rw [hc₁d]; linarith
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁d]; have := inv_pos.mpr hb₂; positivity
  have hc₁b : 1 < c₁ * b₂ := by
    rw [hc₁d]
    have e : (b₂⁻¹ + i11Upper p D E) / 2 * b₂ = (1 + i11Upper p D E * b₂) / 2 := by
      field_simp
    rw [e]; linarith
  -- `B₀`, `Lcap`, `θ₀`
  have hB₀ : 0 ≤ t18pdc3cB0 p := t18pdc3cB0_nonneg p hQ.le
  have hLcap : 0 < max A₀ AH₀ + 1 / (4 * i11Upper p D E) := by positivity
  obtain ⟨θ₀, hθ₀, εD, hεD, HD⟩ := c7r4_deep_ceiling (C := Cs) (b := bs) (r₁ := r₁) (θs := θs)
    (Lcap := max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (aH := aX) k₀ hCs hbs hr₁ hθs hLcap haX
  -- `ν`, `εc`, the chain and O9-PC constants
  obtain ⟨ν₀, hν₀, hν₀1, HEx⟩ := c7r4_hExD_order p hQ hθ₀ Hsh
  have hν : 0 < ν₀ / 2 := by positivity
  have hνν : ν₀ / 2 < ν₀ := by linarith
  have hν1 : ν₀ / 2 < 1 := by linarith
  obtain ⟨εc₀, hεc₀, HEx⟩ := HEx hD hDpre hE hEpre c hprof (ν₀ / 2) hν hνν
  obtain ⟨εc, hεc, hεcle, hεcD⟩ := c7r4_epsc_choice (t18pdc3cB0 p) (ν₀ / 2) hεc₀
  obtain ⟨AHν, AHpc, hAHν, hAHpc, HEx⟩ := HEx εc hεc hεcle
  -- O11's span constant, `mE`
  obtain ⟨Λs, hΛs, HO11⟩ := t18F4_o11C7pc p εc AHpc hεc hAHpc
  -- `ℓ`, the shell depth `N₀`
  obtain ⟨ℓ, hℓ, N₀, HEx⟩ := HEx Λs p₀ hp₀
  obtain ⟨N₃, hN₃⟩ := c7r4_occ_choice (Cs := Cs) (Lcap := max A₀ AH₀ + 1 / (4 * i11Upper p D E))
    k₀ hCs hθs hℓ hLcap.le
  -- the macro depth `N₁`, the bad-event radius `ρ`, the deep and meso depths, `hEx`
  set N₁ : ℕ := max N₀ N₃ with hN₁d
  have hρ : 0 < min (9 / 8 : ℝ) (r₁ / bs ^ N₁) := lt_min (by norm_num) (by positivity)
  obtain ⟨ε₂a, hε₂a, HN₂⟩ := c7r4_deepN_large hbs hr₁ N₀
  obtain ⟨ε₂b, hε₂b, HNm⟩ := c7r4_mesoN_large (r₁ := r₁) hbs hr₁ hν N₀
  obtain ⟨εE, hεE, HExb⟩ := HEx N₁ (le_max_left _ _) (fun ε => c7r4DeepN bs r₁ ε)
    (fun ε => c7N₂ bs r₁ ε (ν₀ / 2))
    ⟨min ε₂a ε₂b, lt_min hε₂a hε₂b, fun ε hε => ⟨HN₂ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩,
      HNm ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩⟩⟩
  -- the arm environment's constants at `ℓp := max ℓp AHo`, the composite box record `K₁`
  set AHo : ℝ := AHpc * ((1 + εc) / εc) + 1 with hAHod
  have hAHo0 : 0 ≤ AHo := by positivity
  obtain ⟨Hm₀, αm, ℓm₀, hHm₀, hα0, hα1, hℓ0, hℓp', Hfam⟩ :=
    Hℓp (max c7r4K0.ℓp AHo) (lt_of_lt_of_le (by norm_num [c7r4K0]) (le_max_left _ _))
  have hrI : 0 < i11Upper p D E * (aX / 2) / 32 := by positivity
  set K₁ : T18C7Consts := c7r4Box c7r4K0 aX (i11Upper p D E * (aX / 2) / 32) AHo haX hrI Hm₀ αm ℓm₀
    hα0 hα1 hℓ0 hℓp' (AHo / t18o17q Cga ^ t18o17n₀ M₀) (t18o17β Cga) (t18o17β_pos hCga) Λs with hK₁d
  have hK₁self : O1BoxAgreeC7 K₁ K₁ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hK₁ℓp, hK₁αm, hK₁Hm, hK₁ℓm⟩ := c7r4Box_agree hK₁self
  -- O1C7Fb at `K₁` and the record's threshold, with the profile set in the good levels
  obtain ⟨σ, -, K, fL, UL, Θ, hag, hctr, ⟨M₁, hM₁0, hcm⟩, ⟨fb, hfb0, hfb⟩, ⟨Jp, hJp, hper⟩, hgood⟩ :=
    Hfam K₁ hK₁ℓp hK₁αm hK₁Hm hK₁ℓm A₀ (min p₀ 1) (lt_min hp₀ one_pos) (min_le_right _ _) b₂
      ⟨hb1, hb2, hb3⟩ c₁ hc₁b aX aX le_rfl le_rfl 0
  obtain ⟨hKaf, hKbf, hKwm, hKa', hKrI, hKℓp, hKHm, hKβm, hKΛ, -, -, -, -⟩ := c7r4Box_agree hag
  have : NeZero Jp := ⟨hJp.ne'⟩
  -- the template binders, the lattice, `Work`, `G`, `hbadW`
  obtain ⟨hΘrec, hctrB, hf, hUo, hfΘ, hsuppA, hUsub, hΘw, hΘUi, hΘU, hΘc1, hΘf, hΘa, hΘb, hΘW,
    hposW, hΘbuf, hΘrI, hΘrG⟩ := c7r4_templateBinders p c hc K Θ fL UL c₁ aX K.b' hctr hKa' le_rfl
  have hδ : (0 : ℝ) < c7r4K0.a_f / 256 := by norm_num [c7r4K0]
  have hδ2 : c7r4K0.a_f / 256 ≤ 1 / 2 := by norm_num [c7r4K0]
  obtain ⟨hmesh, hlat, hnear, hsepM⟩ := c7r4Mesh_spec hd1 hδ hδ2
  set mesh : ℤ → ℝ := c7r4Mesh p.d (c7r4K0.a_f / 256) with hmeshd
  set Ml : ℕ := ⌈64 * K.wm * Real.sqrt p.d / (c7r4K0.a_f / 256)⌉₊ + 1 with hMld
  have : NeZero Ml := ⟨Nat.succ_ne_zero _⟩
  have hsepL : ∀ j, 2 * K.wm * (64 : ℝ) ^ j < Ml * mesh j := hsepM K.wm Ml (by
    rw [hMld]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith))
  set lat : ℤ → Space p.d → Space p.d := c7r4Lat mesh with hlatd
  set Work : Distribution p.d → Space p.d → ℤ → Prop :=
    fun h z j => t18WorkC7xLD p D E c aX aX K Θ Cga M₀ lat h z j with hWorkd
  set G : Set ℤ := t18pdbGoodLevels p q₀ Work with hGd
  have hProfG := hgood lat
  obtain ⟨εB, hεB, HB⟩ := Hbad (max A₀ AH₀) (le_max_right _ _) aX aX K Θ hKaf hKbf hctrB Cga M₀ lat
    hlat p₀ hp₀ (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁)) hρ
  -- the counting constants
  have haD : 0 < K.a' := K.h_thr.1
  set H₀ : ℝ := max 1 (max ((max A₀ AH₀ + 1 / (4 * i11Upper p D E)) / K.a')
    (max K.rG (i11Upper p D E * (aX / 2) / 32))) with hH₀d
  have hH₀1 : 1 ≤ H₀ := le_max_left _ _
  set κ : ℝ := min (1 / 2) (i11Upper p D E * (aX / 2) / (8 * H₀)) with hκd
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨α, hα0, hα1, hγ, r, k, hk, hdecay, hrκ, hrk⟩ :=
    c7r4_counting p.d (K₀ := Km) (B₀ := t18pdc3cB0 p) hθ₀ hκ0 hκ1
  -- `v₀`, and the thresholds in `ε`
  set nc : ℕ := Fintype.card (Fin p.d → ZMod Ml) with hncd
  have hCB := t18pdc3cCB_pos nc Jp hB₀
  set v₀ : ℝ := min 1 (ℓ / (12 * max A₀ AH₀ * t18pdc3cCB nc Jp (t18pdc3cB0 p))) with hv₀d
  have hv₀0 : 0 < v₀ := lt_min one_pos (by positivity)
  set Csm : ℝ := max 192 (2 * K.wm) with hCsmd
  have hCsm : 0 < Csm := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hwm0 : 0 < K.wm := lt_of_lt_of_le (by norm_num) K.wm_ge
  obtain ⟨e₁, he₁, -, Hrec⟩ := c7r4_recSmall hB₀ hC hAUp hM.2.1
  obtain ⟨e₂, he₂, -, Hsm⟩ := c7r4_hsmall p.ξ.1 (fb := fb) hν hν1 hB₀ hC hAUp.le
  obtain ⟨e₃, he₃, -, Hterm⟩ := c7r4_hterm_small (AUp := max A₀ AH₀) hεc hB₀ hC
    (c7r4_hterm_cond hν1 hεc hεcD)
  obtain ⟨γm, hγm, εMs, hεMs, HMs⟩ := c7r4_meso_ceiling (ν := ν₀ / 2) k₀ hCs hbs hr₁ hθs hLcap hν
  obtain ⟨e₄, he₄, -, Hsk⟩ := t18pdc3c_smallness k (a := aX) (C := i11Upper p D E) (ℓ₀ := ℓ)
    (v₀ := v₀) (θ₀ := θ₀) (Cl := aX) (γ := θ₀) haX hC hℓ hv₀0 hθ₀ haX.le hθ₀
  obtain ⟨e₅, he₅, -, Hsm5⟩ := t18pdc3c_smallness k (a := aX) (C := i11Upper p D E) (ℓ₀ := ℓ)
    (v₀ := v₀) (θ₀ := θ₀) (Cl := 1) (γ := γm) haX hC hℓ hv₀0 hθ₀ zero_le_one hγm
  have hr11 : 0 < (r₁ / 11) ^ (1 / (ν₀ / 2)) := by positivity
  obtain ⟨εM, hεM0, hle₁, hleB, hleE, hleD, hle₂, hle₃, hlewm, hle64, hle32, hleC, hle11, hle₄,
      hle₅, hleMs, hlegap⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ e₁ ∧ m ≤ εB ∧ m ≤ εE ∧ m ≤ εD ∧ m ≤ e₂ ∧ m ≤ e₃ ∧
      m ≤ 1 / (16 * K.wm) ∧ m ≤ 1 / 64 ∧ m ≤ (64 : ℝ) ^ (-(32 : ℝ)) ∧ m ≤ 1 / Csm ∧
      m ≤ (r₁ / 11) ^ (1 / (ν₀ / 2)) ∧ m ≤ e₄ ∧ m ≤ e₅ ∧ m ≤ εMs ∧
      m ≤ (64 : ℝ) ^ (-(3 / (1 - ν₀ / 2))) := by
    refine ⟨min e₁ (min εB (min εE (min εD (min e₂ (min e₃ (min (1 / (16 * K.wm)) (min (1 / 64) (min ((64 : ℝ) ^ (-(32 : ℝ))) (min (1 / Csm) (min ((r₁ / 11) ^ (1 / (ν₀ / 2))) (min e₄ (min e₅ (min εMs ((64 : ℝ) ^ (-(3 / (1 - ν₀ / 2))))))))))))))))), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨he₁, hεB, hεE, hεD, he₂, he₃, by positivity, by norm_num, by positivity, by positivity,
        hr11, he₄, he₅, hεMs, by positivity⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  -- the menu facts
  obtain ⟨hpt₁, hpt₂, hband₁, hband₂, hptS, hne, hU₁, hU₂⟩ := c7r4_menuFacts p D c
  have hfM : ∀ i : T18C4Lab p.d, IsCMBounded (fun w => (t18c4Θ Θ i).base.f w) M₁ := by
    intro i
    have e : (fun w => (t18c4Θ Θ i).base.f w) = fL i.1 (i.2.1 + 1) i.2.2 :=
      (hctr i.1 (i.2.1 + 1) i.2.2).hf
    rw [e]; exact hcm _ _ _
  have hH1 : (1 : ℝ) ≤ (128 * Real.sqrt p.d / (c7r4K0.a_f / 256) + 5) ^ p.d :=
    one_le_pow₀ (by have := Real.sqrt_nonneg (p.d : ℝ); have : 0 ≤ 128 * Real.sqrt p.d / (c7r4K0.a_f / 256) := by positivity
                    linarith)
  have hCsm16 : 16 ≤ Csm := le_trans (by norm_num) (le_max_left _ _)
  have hεM1 : ∀ ε ∈ Ioo 0 εM, ε ≤ 1 := fun ε hε => (hε.2.trans_le (hle64.trans (by norm_num))).le
  refine S18PairPredecessorDataRPdC7e.intro (i11Upper p D E) rfl hpt₁ hpt₂ hU₁ hU₂ (t18pdc3cB0 p) hB₀
    (T18C4Lab p.d) nc Jp θ₀ ((128 * Real.sqrt p.d / (c7r4K0.a_f / 256) + 5) ^ p.d) hθ₀.le hH1
    (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
    (fun i => (t18c4Θ Θ i).base.f) hf (fun i => (t18c4Θ Θ i).base.U) hUo
    (fun j => (c7r4_cball_bounded _ _).subset (hUsub j))
    (fun ε R e b m Z => c7r4Fcap (fun i => (t18c4Θ Θ i).base.f) hf k Z) (k * M₁)
    (fun ε R e b m Z => c7r4Fcap_cm _ hf k hM₁0 hfM Z)
    (σ - 1) r k hk (1 / 2) v₀ α κ (by norm_num) hv₀0 (min_le_left _ _) hα0 hα1 hκ0.le hγ hdecay hrk
    (fun ε R e b Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z)
    (fun ε R e b m Z hZ => c7r4Fcap_eq _ hf hZ)
    (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b)
    (fun b => by have := assemblyQ_pos b; positivity)
    c₁ K.b' K.rG H₀ hc₁0 hc₁C K.h_thr.2.1 K.h_thr.2.2.2.2.le εM hεM0
    (fun ε hε => Hrec ε ⟨hε.1, lt_of_lt_of_le hε.2 hle₁⟩)
    (fun ε hε R hR e _ b _ => c7r4Grid_card hδ hε.1 (hεM1 ε hε) hR hd1 b Csm _ _)
    (fun ε _ R hR e _ => hne R hR e.1 e.2)
    t18c4zR t18c4radR (fun i => zpow_pos (by norm_num) _) hsuppA K (t18c4Θ Θ) hΘrec
    (c7r4_hCertM p hQ hD hDpre hE hEpre c K Θ hctrB) K.a' haD le_rfl (ν₀ / 2) ⟨hν, hν1⟩
    (fun ε R e b => c7r4Grid_sep hmesh hsepL Csm _ _ ε R b)
    (fun ε R e b => c7r4Grid_van _ hsuppA hCsm16 _ _ ε R b) hptS
    Work G (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
    (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
      (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
      (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
      (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
    (fun ε hε R hR => HB εM hleB ε hε R hR)
    (fun ε hε R hR => HExb ε ⟨hε.1, lt_of_lt_of_le hε.2 hleE⟩ R hR) ?_ ?_
  · -- `hlabCR`: §17 with the builder and O11's span event
    have hb₂R : T18PDaRange p D E b₂ := ⟨hb1, hb2, hb3⟩
    have hfL : ∀ i : T18C4Lab p.d, (t18c4Θ Θ i).base.f = fL i.1 (i.2.1 + 1) i.2.2 :=
      fun i => (hctr i.1 (i.2.1 + 1) i.2.2).hf
    have hfb' : ∀ i z, |(t18c4Θ Θ i).base.f z| ≤ fb := fun i z => by rw [hfL i]; exact hfb _ _ _ _
    have hFsum : ∀ (ε R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
        (b : ℕ × Fin (Fintype.card (Fin p.d → ZMod Ml)) × Fin Jp × ℕ) (m : ℕ)
        (Z : Finset (T18C4Lab p.d)) (z : Space p.d),
        c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z z = ∑ i ∈ Z, (t18c4Θ Θ i).base.f z :=
      fun _ _ _ _ _ Z z => c7r4Fs_apply _ hf Z z
    have hεlt : ∀ ε ∈ Ioo 0 εM, ∀ e : ℝ, εM ≤ e → ε < e := fun ε hε e he => lt_of_lt_of_le hε.2 he
    have hεM1' : εM ≤ 1 := hle64.trans (by norm_num)
    have hεMν : 11 * εM ^ (ν₀ / 2) ≤ r₁ := c7r4_eleven hr₁ hν hεM0.le hle11
    have hAη : ∀ ε ∈ Ioo 0 εM, max A₀ AH₀ + 2 * s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε ≤
        max A₀ AH₀ + 1 / (4 * i11Upper p D E) :=
      fun ε hε => by linarith [c7r4_eta_le hB₀ hC hε.1 (hεM1 ε hε)]
    have hspanE := HO11 D E c hcpos (max A₀ AH₀) A₀ (min p₀ 1) (t08gaPt₁ p D c) (t08gaPt₂ p D c)
      hpt₁ hpt₂ Wm₁ Wm₂ (i11Upper p D E) (t18pdc3cB0 p) Ml Jp θ₀
      (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
      (fun i => (t18c4Θ Θ i).base.f)
      (fun ε R e b m Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1) k (1 / 2) v₀ εM Θ
      Work G (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
      (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
        (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
        (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
        (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
      aX aX AHo K (ν₀ / 2) Λs Cs bs r₁ (fun ε => ⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀)
      (fun ε => c7N₂ bs r₁ ε (ν₀ / 2)) (c7r4Prof Jp) K.wm aX fb ⟨hν, hν1⟩ hB₀ hεcD hKΛ
      (by linarith) hctrB hsuppA hfb' hFsum
      (fun ε hε => Hsm ε ⟨hε.1, hεlt ε hε e₂ hle₂⟩)
    have hidem : ∀ j z, lat j (lat j z) = lat j z := fun j z => c7r4Lat_idem hmesh j z
    obtain ⟨hW7o, hWfac, hW7⟩ := c7r4_workXLD_facts p D E c aX aX K Θ Cga M₀ lat hidem
    have hρc2 : 2 ≤ K.ρc := K.ρc_eq.ge
    have hρcw : K.ρc ≤ K.wm := by have := K.h_wm; have := K.ρc_eq; linarith
    have hrI0 : 0 < K.rI := K.h_thr.2.2.2.1
    have hrG0 : 0 < K.rG := K.h_thr.2.2.2.2
    have hrGH : K.rG ≤ H₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hrIH : K.rI ≤ H₀ :=
      le_trans hKrI (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hrIlt : K.rI < i11Upper p D E * (aX / 2) / 16 := by linarith
    have hεw : ∀ ε ∈ Ioo 0 εM, K.wm * ε ≤ 1 / 16 := fun ε hε => by
      have h1 : ε ≤ 1 / (16 * K.wm) := hε.2.le.trans hlewm
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 16 * K.wm)] at h1
      linarith
    have hε48 : ∀ ε ∈ Ioo 0 εM, 48 * ε ≤ 1 := fun ε hε => by linarith [hε.2]
    have hηn : ∀ ε ∈ Ioo 0 εM, 0 ≤ max A₀ AH₀ + 2 * s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε :=
      fun ε hε => by
        have : 0 ≤ s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε := le_max_right _ _
        linarith
    have hterm := c7r4_hterm_design (M := Ml) (J := Jp) (mesh := mesh) (Csm := Csm)
      (t08gaPt₁ p D c) (t08gaPt₂ p D c) hεc hν.le hεM1'
      (fun ε hε => Hterm ε ⟨hε.1, hεlt ε hε e₃ hle₃⟩) hηn
    have hspanIn := t18F4_o12C7A p D E c _ _ _ _ _ hpt₁ hpt₂ _ _ _ _ _ _ _
      (fun i => (t18c4Θ Θ i).base.f) _ _ _ _ _ _ _ _ _ _ _ _ _ hctrB hspanE
    have hbuild := o16c7_o13c7bVH_holds p D E c hcpos (max A₀ AH₀) A₀ (min p₀ 1)
      (t08gaPt₁ p D c) (t08gaPt₂ p D c) hpt₁ hpt₂ hband₁ hband₂ Wm₁ Wm₂ (i11Upper p D E)
      (t18pdc3cB0 p) Ml Jp θ₀
      (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
      (fun i => (t18c4Θ Θ i).base.f) (fun i => (t18c4Θ Θ i).base.U)
      (fun ε R e b m Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1) r k (1 / 2) v₀ κ
      (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b) c₁ εM Θ K.a' Work G
      (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
      (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
        (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
        (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
        (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
      aX aX K εc AHpc AHo (ν₀ / 2) Λs Cs bs r₁
      (fun ε => ⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (fun ε => c7N₂ bs r₁ ε (ν₀ / 2)) (c7r4Prof Jp)
      K.wm aX K.ρc fb K.b' K.rG K.rI H₀ K.rG K.rI
      hεw hε48 (c7r3_hwin hbs hν.le hν1.le hεM1' hεMν) hεc hAHpc le_rfl hKℓp hν hB₀ rfl hk haX
      hKa' le_rfl le_rfl hC (fun b => rfl) hρc2 hρcw hH₀1 hrG0.le hrGH hrI0.le hrIH hrIlt hrκ le_rfl
      hfb' hFsum hsuppA hUsub hΘw hΘUi hΘU hΘc1 hΘf hΘa K.h_thr.2.1.le (fun b => le_rfl) hΘb hΘW
      hposW hΘbuf ⟨hrI0.le, le_rfl⟩ ⟨hrG0.le, le_rfl⟩ hΘrI hΘrG hterm (c7r4_harmsIn p D c K Θ hctrB)
      hspanIn hW7 hctrB
    have hεC : ∀ ε ∈ Ioo 0 εM, Csm * ε ≤ 1 := fun ε hε => by
      have h1 : ε ≤ 1 / Csm := hε.2.le.trans hleC
      rw [le_div_iff₀ hCsm] at h1
      linarith
    have H17 := c7r4_hlabCR_of_parts p D E c hcpos hc (max A₀ AH₀) A₀ (min p₀ 1)
      (t08gaPt₁ p D c) (t08gaPt₂ p D c) hpt₁ hpt₂ hband₁ hband₂ Wm₁ Wm₂ (i11Upper p D E)
      (t18pdc3cB0 p) Ml Jp θ₀
      (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
      (fun i => (t18c4Θ Θ i).base.f) (fun i => (t18c4Θ Θ i).base.U)
      (fun ε R e b m Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1)
      (c7r4ProfAt p D E c A₀ (min p₀ 1) b₂ (σ - 1)) (c7r4ProfAt_sub (σ - 1) hb₂R) r k (1 / 2) v₀ κ
      (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b) c₁ εM Θ K.a' Work G
      (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
      (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
        (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
        (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
        (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
      aX aX K Cga M₀ εc AHpc AHo (ν₀ / 2) Λs ℓ Cs bs r₁ (⌈θs * N₁⌉₊ - k₀) N₁
      (fun ε => ⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (fun ε => c7N₂ bs r₁ ε (ν₀ / 2))
      (fun ε => ⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) (fun ε => c7r4DeepN bs r₁ ε)
      (c7r4Prof Jp) K.wm aX lat (c7r4Idx mesh) mesh hW7o (fun ω z j _ => c7r4Lat_site hmesh j z)
      hWfac (fun z j => hnear j z) (fun ω => c7r4_workCrossing_of_workXLD p D E c aX aX K Θ Cga M₀ lat hδ2 hlat ω)
      (c7r4_hgridD_design p D E Ml Jp Θ (fun z j k => (hper z j k).1) hmesh (t08gaPt₁ p D c) (t08gaPt₂ p D c) c Work G hεC)
      (fun ε hε R hR ω h => c7r4ExD_facts h)
      (c7r4_hdensG_profAt p D E c A₀ (min p₀ 1) b₂ (σ - 1) hProfG (by norm_num) hle64)
      hle64 hle32 hCs.le hbs hr₁ hbr₁ (min_le_left _ _) (min_le_right _ _)
      (hN₃ N₁ (le_max_right _ _)) hAη hB₀ hθ₀.le haX hAUp hℓ (min_le_right _ _) hmesh hsepL haX
      (fun ε hε => (HD ε ⟨hε.1, hεlt ε hε εD hleD⟩).1)
      (fun ε hε => (HD ε ⟨hε.1, hεlt ε hε εD hleD⟩).2)
      (fun ε hε => (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).1)
      (fun ε hε => c7r4_smallN_mono haX (Nat.cast_nonneg _) (sq_nonneg _)
        (HD ε ⟨hε.1, hεlt ε hε εD hleD⟩).2 (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).2.1)
      (fun ε hε => c7r4_smallN_mono haX (Nat.cast_nonneg _) (sq_nonneg _)
        (HMs ε ⟨hε.1, hεlt ε hε εMs hleMs⟩) (Hsm5 ε hε.1 (hεlt ε hε e₅ hle₅)).2.1)
      (fun ε hε => (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).2.2.1)
      (fun ε hε => (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).2.2.2)
      hΛs.le hν.le (fun ε hε => c7r4_gap_small hν1 hε.1 (hε.2.le.trans hlegap))
      hCga hAHo0 hKHm hKβm hbuild hspanE
    exact H17
  · -- `hlabLCV`: §20 at the design, then the narrower profile set
    obtain ⟨hgDae, hgEae, hfinae⟩ := c7r4_aeFacts p hQ hD hDpre hE hEpre c
    have H20 := c7r4_hlabLCV_design p D E c (max A₀ AH₀) A₀ (min p₀ 1) (t08gaPt₁ p D c)
      (t08gaPt₂ p D c) Wm₁ Wm₂ (i11Upper p D E) hpt₁ hpt₂ (t18pdc3cB0 p) Ml Jp θ₀ mesh hmesh Csm
      (fun i => (t18c4Θ Θ i).base.f) (fun i => (t18c4Θ Θ i).base.U)
      (fun ε R e b Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1) r k (1 / 2) κ
      (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b) c₁ K.b' K.rG H₀ εM K Θ fL UL
      K.a' hgDae hgEae hfinae hcpos hc hctr hfΘ hsuppA hsepL (le_max_left _ _) (le_max_right _ _)
      hUsub (fun ε R e b Z w => c7r4Fs_apply _ hf Z w) (fun b => le_rfl) le_rfl hAUp haD
      (fun ε hε => by
        have h1 := c7r4_eta_le hB₀ hC hε.1 (hεM1 ε hε)
        have h2 : (max A₀ AH₀ + 2 * s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε) / K.a' ≤
            (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) / K.a' :=
          div_le_div_of_nonneg_right (by linarith) haD.le
        exact h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
    exact fun Sel hSel ε hε R hR hd => H20 Sel hSel ε hε R hR
      (t18pda_scaleDensityAt_mono (c7r4ProfAt_sub (σ - 1) ⟨hb1, hb2, hb3⟩) hd)

/-- **Field 4 from the revision-4 list** (through the record C7e and its field theorem). -/
theorem o16c7e_field (p : Parameters) (hQ : 0 < Q p) (hO : T18F4ObligationsC7d p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_recordDataC7e p hQ (o16_spanClauseNullMeas_holds p)
    (o16c7e_holds p hQ hO)

end F7

end PositiveQMetric

#print axioms PositiveQMetric.T18F4ObligationsC7d.o1F
#print axioms PositiveQMetric.T18F4ObligationsC7d.o1C7
#print axioms PositiveQMetric.T18F4ObligationsC7d.escGB
#print axioms PositiveQMetric.T18F4ObligationsC7d.o3o
#print axioms PositiveQMetric.c7r4_workO_marginal_union
#print axioms PositiveQMetric.c7r4_goodLevel
#print axioms PositiveQMetric.c7r4_hbadW
#print axioms PositiveQMetric.c7r4Ex_real_le
#print axioms PositiveQMetric.c7r4_r3share
#print axioms PositiveQMetric.c7r4_hEx_escG
#print axioms PositiveQMetric.c7r4_premEO
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_obligationsC7d
#print axioms PositiveQMetric.c7r4_window_cycle
#print axioms PositiveQMetric.c7r4_window_cycle_escG
#print axioms PositiveQMetric.c7r4_labelAt_rewindow
#print axioms PositiveQMetric.c7r4_heavyBin_twoWindow
#print axioms PositiveQMetric.c7r4_deepN_window
#print axioms PositiveQMetric.c7r4_deep_ceiling
#print axioms PositiveQMetric.c7r4_labelAt_mono
#print axioms PositiveQMetric.c7r4_labelAt_workV
#print axioms PositiveQMetric.c7r4_premC7pc_of_labels
#print axioms PositiveQMetric.c7r4_mid_subset_V
#print axioms PositiveQMetric.c7r4_crossD3a_locality
#print axioms PositiveQMetric.c7r4_workX_locality
#print axioms PositiveQMetric.c7r4_workCrossing_of_workX
#print axioms PositiveQMetric.c7r4_goodLevelX_union
#print axioms PositiveQMetric.c7r4_hbadWX
#print axioms PositiveQMetric.c7r4_crossD3a_marginal
#print axioms PositiveQMetric.c7r4_goodLevelX
#print axioms PositiveQMetric.c7r4_locality_relocate
#print axioms PositiveQMetric.c7r4_relocPair
#print axioms PositiveQMetric.c7r4_workXL_locality
#print axioms PositiveQMetric.c7r4_hbadWL
#print axioms PositiveQMetric.c7r4_goodLevel_relocate
#print axioms PositiveQMetric.c7r4_workCrossing_of_workXL
#print axioms PositiveQMetric.c7r4_labelAt_workVG
#print axioms PositiveQMetric.c7r4_labelAt_toId
#print axioms PositiveQMetric.c7r4_premC7pc_of_labelsG
#print axioms PositiveQMetric.c7r4Lat_idem
#print axioms PositiveQMetric.c7r4Lat_site
#print axioms PositiveQMetric.c7r4Lat_near
#print axioms PositiveQMetric.c7r4Mesh_spec
#print axioms PositiveQMetric.c7r4_hlabCR_of_parts
#print axioms PositiveQMetric.c7r4_card_sd_le
#print axioms PositiveQMetric.c7r4ExD_facts
#print axioms PositiveQMetric.c7r4ExD_real_le
#print axioms PositiveQMetric.c7r4_dense_of_forall
#print axioms PositiveQMetric.c7r4_allGood_XL
#print axioms PositiveQMetric.c7r4LevOf_radIdx
#print axioms PositiveQMetric.c7r4LevOf_lower
#print axioms PositiveQMetric.c7r4_kk_lt_of_period
#print axioms PositiveQMetric.c7r4Grid_mem
#print axioms PositiveQMetric.c7r4Grid_card
#print axioms PositiveQMetric.c7r4Grid_sep
#print axioms PositiveQMetric.c7r4Grid_van
#print axioms PositiveQMetric.c7r4Grid_band
#print axioms PositiveQMetric.c7r4_hgridD_design
#print axioms PositiveQMetric.c7r4_hlabLCV_design
#print axioms PositiveQMetric.c7r4_templateBinders
#print axioms PositiveQMetric.c7r4_locality_mono
#print axioms PositiveQMetric.c7r4_workXLD_locality
#print axioms PositiveQMetric.c7r4_workXLD_facts
#print axioms PositiveQMetric.c7r4_workCrossing_of_workXLD
#print axioms PositiveQMetric.c7r4_goodLevel_and
#print axioms PositiveQMetric.c7r4_hbadWLD
#print axioms PositiveQMetric.c7r4_sup_placed
#print axioms PositiveQMetric.c7r4_o1c7Fb_at
#print axioms PositiveQMetric.c7r4_o1c7Fb_of_construct
#print axioms PositiveQMetric.c7r4Grid_window
#print axioms PositiveQMetric.c7r4_hterm_design
#print axioms PositiveQMetric.c7r4_rpow_logb
#print axioms PositiveQMetric.c7r4_hterm_small
#print axioms PositiveQMetric.T18F4ObligationsC7d.o1Fb
#print axioms PositiveQMetric.c7r4Adjust_spec
#print axioms PositiveQMetric.c7r4Adjust_agree
#print axioms PositiveQMetric.c7r4Fcap_eq
#print axioms PositiveQMetric.c7r4Fcap_cm
#print axioms PositiveQMetric.c7r4_hCertM
#print axioms PositiveQMetric.c7r4_menuFacts
#print axioms PositiveQMetric.c7r4_aeFacts
#print axioms PositiveQMetric.c7r4AdjustΛ_agree
#print axioms PositiveQMetric.c7r4_harmsIn
#print axioms PositiveQMetric.c7r4ProfAt_sub
#print axioms PositiveQMetric.c7r4ProfAt_transport
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusPdC7e
#print axioms PositiveQMetric.c7r4_recordC7e_of_C7d
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_recordDataC7e
#print axioms PositiveQMetric.c7r4_recordDataC7e_of_C7d
#print axioms PositiveQMetric.c7r4_window_one
#print axioms PositiveQMetric.c7r4_dense_of_sub
#print axioms PositiveQMetric.c7r4_hdensG_profAt
#print axioms PositiveQMetric.c7r4_goodLevel_XLD
#print axioms PositiveQMetric.c7r4_certProfAt
#print axioms PositiveQMetric.c7r4_profAt_goodXLD
#print axioms PositiveQMetric.c7r4_cross_uniform
#print axioms PositiveQMetric.c7r4_henv
#print axioms PositiveQMetric.c7r4_marginal_order
#print axioms PositiveQMetric.c7r4Box_agree
#print axioms PositiveQMetric.c7r4_counting
#print axioms PositiveQMetric.c7r4_hsmall
#print axioms PositiveQMetric.c7r4_mac_E
#print axioms PositiveQMetric.c7r4_hExD_order
#print axioms PositiveQMetric.c7r4_epsc_choice
#print axioms PositiveQMetric.c7r4_hterm_cond
#print axioms PositiveQMetric.c7r4_c7N₂_eq_deep
#print axioms PositiveQMetric.c7r4_meso_ceiling
#print axioms PositiveQMetric.c7r4_deepN_large
#print axioms PositiveQMetric.c7r4_mesoN_large
#print axioms PositiveQMetric.c7r4_occ_choice
#print axioms PositiveQMetric.c7r4_gap_small
#print axioms PositiveQMetric.c7r4_recSmall
#print axioms PositiveQMetric.c7r4_cball_bounded
#print axioms PositiveQMetric.c7r4_eta_le
#print axioms PositiveQMetric.c7r4_eleven
#print axioms PositiveQMetric.c7r4_smallN_mono
#print axioms PositiveQMetric.o16c7e_holds
#print axioms PositiveQMetric.o16c7e_field
