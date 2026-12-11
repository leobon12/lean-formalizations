import PositiveQMetric.S18.O17LocWork
import PositiveQMetric.S18.O17LocMeas
import PositiveQMetric.S18.O17C6Occ
import PositiveQMetric.Interfaces.I11Close2

/-!
# O17-Loc: the occupation event made local, inside the working predicate (QAUDIT-9 §M3, Q70)

The repair of the unfed occupation event (O) (AUD-KT-1 F1, AUD-KT-2 F2, ruling Q69; QAUDIT-9 §M3,
ruling Q70): O17's local sub-event `t18o17ShellWin` at the label `(z, 64^{j+1})` is put into the
working predicate.

* (1) `o17loc_locality`: the shell-window event at the label is local in the form
  `T18PDbWorkingLocality`, at O3C7's annulus pair `(a_f/128, 64(√d b_f + 1))`, on O3C7's domain
  `ann z (a_f r/2) ((√d b_f + 1) r)`, INCLUDING its null-measurability
  (`o17loc_shellWin_nullMeasurable`, `O17LocMeas.lean`: the failure of the window is a countable
  union of projections of Borel relations on `ℝ^d × (ℕ → codes × speeds)`, through the code form of
  the all-arm annulus property, `o17loc_allArm_iff_code`, `O17LocCode.lean`).
* (2) `o17loc_work_locality` and §M's exact form `o3c7o_holds : T18F4O3C7o p`: the combined
  predicate `t18WorkC7o = t18WorkC7 ∧ t18o17ShellWin` is local with the same pair, for every
  `Cga, M₀`.
* (3) `o17loc_marginal` (O17's marginal: `Cga` from `p` only; `M₀` from the budget only),
  `o17loc_goodLevel_union` (the union bound behind §M's five parts at `q₀/5`), and
  `o17loc_order` (the order of constants: `Cga`; `K₀`'s `a_f, b_f` ⟹ the pair ⟹ `q₀`; `M₀(q₀/5)`;
  then `Hm, βm` raised in a record `o17locRaise K₀ …` with the SAME `a_f, b_f`, so the same pair and
  the same `q₀`: no cycle).
* (4) `o17loc_occ_of_shellWin` (deterministic: shell window + continuous identity ⟹
  `c7OccEvent … AHo z r` when `AHo / q^{n₀} ≤ K.Hm`, `K.βm ≤ β`), its label form on the combined
  predicate `o17loc_occ_of_work`, and the almost sure form `o17loc_occ_ae`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The null-measurability, discharged -/

/-- Canonical rules have almost surely bounded balls (`0 < Q`). -/
theorem o17loc_canonical_mbb (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  exact I13CanonicalBoundedBallsInput_holdsA H D hD

/-- **The named hypothesis of `O17LocWork.lean`, PROVED**. -/
theorem o17loc_shellWinNullMeas_holds (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (C : ℝ) (M₀ : ℕ) :
    O17LocShellWinNullMeas p D C M₀ :=
  fun z j => o17loc_shellWin_nullMeasurable p hDpre hBD C z _ M₀

/-! ## §2. (1) and (2): locality -/

/-- **O17-Loc (1), PROVED**: O17's shell-window event at the label `(z, 64^{j+1})` is local in
the form `T18PDbWorkingLocality` with O3C7's pair `a = a_f/128`, `b = 64(√d b_f + 1)`, on O3C7's
domain `o3c7V K z 64^{j+1} = ann z (a_f 64^{j+1}/2) ((√d b_f + 1) 64^{j+1})` recentred on
`∂B(z, 64^{j+1})`, with its null-measurability. -/
theorem o17loc_locality (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (K : T18C7Consts)
    (C : ℝ) (M₀ : ℕ) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18o17ShellWin (D h).toExtMetric C z ((64 : ℝ) ^ (j + 1)) M₀) :=
  o17loc_locality_of_meas p hDpre hBD K C M₀ (o17loc_shellWinNullMeas_holds p hDpre hBD C M₀)

/-- O17-Loc (1) for canonical rules. -/
theorem o17loc_locality_canonical (p : Parameters) (hQ : 0 < Q p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (K : T18C7Consts) (C : ℝ) (M₀ : ℕ) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18o17ShellWin (D h).toExtMetric C z ((64 : ℝ) ^ (j + 1)) M₀) :=
  o17loc_locality p hDpre (o17loc_canonical_mbb p hQ hD) K C M₀

/-- **O17-Loc (2), PROVED**: the combined predicate `t18WorkC7 ∧ t18o17ShellWin` is local with
O3C7's pair (from `o3c7_holds`), for every `C, M₀`. -/
theorem o17loc_work_locality (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1)
    (C : ℝ) (M₀ : ℕ) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => o17locWork p D E c aH aO K Θ C M₀ h z j) :=
  o17loc_work_locality_of_meas p hQ hD hDpre hE hEpre c aH aO K Θ hΘ C M₀
    (o17loc_shellWinNullMeas_holds p hDpre (o17loc_canonical_mbb p hQ hD) C M₀)

/-! ## §3. QAUDIT-9 §M3's typed forms, verbatim -/

/-- **The combined working predicate** (QAUDIT-9 §M3, verbatim). -/
def t18WorkC7o (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    (h : Distribution p.d) (z : Space p.d) (j : ℤ) : Prop :=
  t18WorkC7 p D E c aH aO K Θ h z j ∧
  t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀

/-- **O3C7o** (QAUDIT-9 §M3, verbatim): the combined predicate is local with O3C7's annulus pair,
for every `Cga, M₀`. -/
def T18F4O3C7o (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
      (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
        (Θ z J k).base.U (Θ z J k).base.c1) →
      ∀ (Cga : ℝ) (M₀ : ℕ),
        T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
          (fun h z j => t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j)

/-- **§M3's `T18F4O3C7o`, PROVED** (with the null-measurability of the shell window). -/
theorem o3c7o_holds (p : Parameters) : T18F4O3C7o p := by
  intro hQ D E hD hDpre hE hEpre c aH aO K Θ hΘ Cga M₀
  exact o17loc_work_locality p hQ hD hDpre hE hEpre c aH aO K Θ hΘ Cga M₀

/-! ## §4. (3): the marginal, the union bound and the order of constants -/

/-- **O17-Loc (3), O17's marginal** (§M3's first extraction): one constant `Cga ≥ 0` (T08-GA's,
depending on `p` only), and for each budget `q₅ > 0` one threshold `M₀` (depending on `q₅` and `p`
only) with `P(¬ ShellWin) ≤ q₅` at every canonical rule, radius and centre. -/
theorem o17loc_marginal (p : Parameters) (hQ : 0 < Q p) :
    ∃ Cga : ℝ, 0 ≤ Cga ∧ ∀ q₅ : ℝ, 0 < q₅ → ∃ M₀ : ℕ, ∀ D : Rule p, Canonical p D →
      PreStrong p D → ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z r M₀} ≤ ENNReal.ofReal q₅ := by
  obtain ⟨C, hC, Cc, hCc, hdens⟩ := t08ga_density (t08ga_localVertexShell p hQ)
  refine ⟨C, hC, fun q₅ hq₅ => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < q₅ / Cc :=
    exists_pow_lt_of_lt_one (div_pos hq₅ hCc) (by norm_num)
  refine ⟨N + 2, fun D hD hDpre r hr z => ?_⟩
  obtain ⟨c, -, hc⟩ := i11_exists_rescalingProfile p (s09_uniformEstimates_holds p hQ) hD hDpre
  obtain ⟨hcr, E', hE'c, hE'p, hid⟩ := hc r hr
  calc i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) C z r (N + 2)}
      ≤ i11Law p {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 (N + 2)} :=
        t18o17_shellWin_label p hD hr hcr hid z C (N + 2)
    _ ≤ ENNReal.ofReal (Cc * (1 / 2) ^ (N + 1)) :=
        t18o17_unit_bound p hdens hCc hE'c hE'p N
    _ ≤ ENNReal.ofReal q₅ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Cc * (1 / 2 : ℝ) ^ N < q₅ := by
          rw [lt_div_iff₀ hCc] at hN; linarith
        have h2 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        nlinarith [mul_le_mul_of_nonneg_left h2 hCc.le]

/-- The marginal at the labels `(z, 64^{j+1})`. -/
theorem o17loc_marginal_label (p : Parameters) (hQ : 0 < Q p) :
    ∃ Cga : ℝ, 0 ≤ Cga ∧ ∀ q₅ : ℝ, 0 < q₅ → ∃ M₀ : ℕ, ∀ D : Rule p, Canonical p D →
      PreStrong p D → ∀ (z : Space p.d) (j : ℤ),
        i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
          ENNReal.ofReal q₅ := by
  obtain ⟨Cga, hC, hM⟩ := o17loc_marginal p hQ
  refine ⟨Cga, hC, fun q₅ hq₅ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hM q₅ hq₅
  exact ⟨M₀, fun D hD hDpre z j => hM₀ D hD hDpre _ (zpow_pos (by norm_num) _) z⟩

/-- **The union bound behind §M's budget**: a good level of `t18WorkC7` at `q₁` where the shell
window fails with probability `≤ q₂` at every centre is a good level of `t18WorkC7o` at
`q₁ + q₂` (§M: `q₁ = 4q₀/5` from C7's four parts, `q₂ = q₀/5`). -/
theorem o17loc_goodLevel_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Cga : ℝ) (M₀ : ℕ)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) {j : ℤ}
    (hj : j ∈ t18pdbGoodLevels p q₁ (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j))
    (hwin : ∀ z : Space p.d,
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal q₂) :
    j ∈ t18pdbGoodLevels p (q₁ + q₂)
      (fun h z j => t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j) := by
  intro z
  have hsub : {h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j} ⊆
      {h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
        {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} := by
    intro h hh
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    exact hh ⟨hno.1, hno.2⟩
  calc i11Law p {h | ¬ t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j}
      ≤ i11Law p ({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
        {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀}) := measure_mono hsub
    _ ≤ ENNReal.ofReal q₁ + ENNReal.ofReal q₂ :=
        (measure_union_le _ _).trans (add_le_add (hj z) (hwin z))
    _ = ENNReal.ofReal (q₁ + q₂) := (ENNReal.ofReal_add hq₁ hq₂).symm

/-- **Raising `Hm` and lowering `βm` in a C7 record** keeps every other field (in particular
`a_f, b_f`, hence O3C7's locality pair). -/
def o17locRaise (K₀ : T18C7Consts) (H β : ℝ) (hβ : 0 < β) : T18C7Consts :=
  { K₀ with
    Hm := max K₀.Hm H
    βm := min K₀.βm β
    h_mod := ⟨lt_max_of_lt_left K₀.h_mod.1, K₀.h_mod.2.1, K₀.h_mod.2.2.1,
      lt_min K₀.h_mod.2.2.2.1 hβ, (min_le_left _ _).trans K₀.h_mod.2.2.2.2⟩
    h_nondeg := ⟨K₀.h_nondeg.1.trans (le_max_left _ _),
      K₀.h_nondeg.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by rw [K₀.ρc_eq]; norm_num))⟩ }

theorem o17locRaise_a_f (K₀ : T18C7Consts) (H β : ℝ) (hβ : 0 < β) :
    (o17locRaise K₀ H β hβ).a_f = K₀.a_f := rfl

theorem o17locRaise_b_f (K₀ : T18C7Consts) (H β : ℝ) (hβ : 0 < β) :
    (o17locRaise K₀ H β hβ).b_f = K₀.b_f := rfl

/-! ## §5. (4): the deterministic occupation step -/

/-- **O17-Loc (4), PROVED** (§M3's second extraction): the shell window at `(z, r)` and the
continuity of the identity give C7's occupation event `c7OccEvent … AHo z r` as soon as
`AHo / q^{n₀} ≤ K.Hm` and `K.βm ≤ β` (`q = t18o17q Cga`, `n₀ = t18o17n₀ M₀`, `β = t18o17β Cga`). -/
theorem o17loc_occ_of_shellWin {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18C7Consts}
    {AHo Cga : ℝ} {M₀ : ℕ} {z : Space p.d} {r : ℝ} {ω : Distribution p.d}
    (hval : Continuous (i11Metric D ω).val) (hC : 0 ≤ Cga) (hr : 0 < r)
    (hu : 0 ≤ i11RawUnit p c r z ω) (hAHo : 0 ≤ AHo)
    (hwin : t18o17ShellWin (i11Metric D ω) Cga z r M₀)
    (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm) (hβ : K.βm ≤ t18o17β Cga) :
    ω ∈ c7OccEvent p D c K AHo z r := by
  intro R L Q hgeo hunit hspan _ _ h0' hL' hbox
  have hS : 0 ≤ AHo * i11RawUnit p c r z ω := mul_nonneg hAHo hu
  intro τ hτ hcol hx2 δ hδ hδ1
  have hx1 : 2 * r ≤ cubicalRadius ((Q τ : Space p.d) - z) := by
    have := hcol.1; rw [K.ρc_eq] at this; exact this
  have hocc := t18o17_occ_of_shellWin hval hC hr hwin hS hgeo hunit hspan h0' hL' hbox hx1 hx2
    δ hδ hδ1
  have hmono : AHo * i11RawUnit p c r z ω / t18o17q Cga ^ t18o17n₀ M₀ * δ ^ t18o17β Cga ≤
      K.Hm * i11RawUnit p c r z ω * δ ^ K.βm := by
    have hp1 : δ ^ t18o17β Cga ≤ δ ^ K.βm := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hβ
    have hp0 : 0 ≤ δ ^ t18o17β Cga := Real.rpow_nonneg hδ.le _
    have hK0 : 0 ≤ K.Hm := K.h_mod.1.le
    calc AHo * i11RawUnit p c r z ω / t18o17q Cga ^ t18o17n₀ M₀ * δ ^ t18o17β Cga
        = (AHo / t18o17q Cga ^ t18o17n₀ M₀) * i11RawUnit p c r z ω * δ ^ t18o17β Cga := by ring
      _ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ t18o17β Cga :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHm hu) hp0
      _ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg hK0 hu)
  refine ⟨fun t ht hball => ?_, fun t ht hball => ?_⟩
  · exact (hocc τ hτ t ⟨hτ.1.trans ht.1, ht.2⟩ (by simp [hδ.le, hr.le, mul_nonneg])
      (hball t ⟨ht.1, le_rfl⟩)).trans hmono
  · exact (hocc t ⟨ht.1, ht.2.trans hτ.2⟩ τ hτ (hball t ⟨le_rfl, ht.2⟩)
      (by simp [hδ.le, hr.le, mul_nonneg])).trans hmono

/-- **(4) at the label, on the combined predicate**. -/
theorem o17loc_occ_of_work {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {aH aO : ℝ}
    {K : T18C7Consts} {Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d} {Cga AHo : ℝ} {M₀ : ℕ}
    {h : Distribution p.d} {z : Space p.d} {j : ℤ}
    (hW : t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j) (hval : Continuous (i11Metric D h).val)
    (hC : 0 ≤ Cga) (hc : 0 ≤ c ((64 : ℝ) ^ (j + 1))) (hAHo : 0 ≤ AHo)
    (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm) (hβ : K.βm ≤ t18o17β Cga) :
    h ∈ c7OccEvent p D c K AHo z ((64 : ℝ) ^ (j + 1)) :=
  o17loc_occ_of_shellWin hval hC (zpow_pos (by norm_num) _)
    (mul_nonneg hc (Real.exp_pos _).le) hAHo hW.2 hHm hβ

/-- **(4), almost surely, for every label at once** (canonical `D`: continuity of the identity
from bounded balls). -/
theorem o17loc_occ_ae (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (E : Rule p) {c : ℝ → ℝ} (hc : ∀ r, 0 ≤ c r) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) {Cga AHo : ℝ} (M₀ : ℕ) (hC : 0 ≤ Cga)
    (hAHo : 0 ≤ AHo) (hHm : AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm) (hβ : K.βm ≤ t18o17β Cga) :
    ∀ᵐ h ∂i11Law p, ∀ (z : Space p.d) (j : ℤ), t18WorkC7o p D E c aH aO K Θ Cga M₀ h z j →
      h ∈ c7OccEvent p D c K AHo z ((64 : ℝ) ^ (j + 1)) := by
  filter_upwards [o17loc_canonical_mbb p hQ hD] with h hh z j hW
  exact o17loc_occ_of_work hW (t18wl_continuous_val_of_mbb (D h) hh) hC (hc _) hAHo hHm hβ

/-! ## §6. The order of constants (no cycle against `q₀(d, a, b)`) -/

/-- **O17-Loc (3), the order of constants, PROVED**: `Cga` (from `p`); for each C7 record `K₀`,
O4's `q₀` at O3C7's pair of `K₀` (`t18pdb_denseWorking_of_locality`: depends on `d, a_f, b_f`
only); for each `AHo ≥ 0`, the threshold `M₀ = M₀(q₀/5)` (the marginal at `q₀/5`); then the record
`K = o17locRaise K₀ (AHo/q^{n₀(M₀)}) β(Cga)`, which has the SAME `a_f, b_f` as `K₀` (so the same
locality pair and the same `q₀`), satisfies O17's deterministic step. Nothing chosen later feeds
back into `q₀`. -/
theorem o17loc_order (p : Parameters) (hQ : 0 < Q p) :
    ∃ Cga : ℝ, 0 ≤ Cga ∧ ∀ K₀ : T18C7Consts, ∃ q₀ : ℝ, 0 < q₀ ∧
      (∀ Work : Distribution p.d → Space p.d → ℤ → Prop,
        T18PDbWorkingLocality p (K₀.a_f / 128) (64 * (Real.sqrt p.d * K₀.b_f + 1)) Work →
        S18DenseWorkingLabelConcentrationInput (i11Law p) Work (t18pdbGoodLevels p q₀ Work)) ∧
      ∀ AHo : ℝ, 0 ≤ AHo → ∃ M₀ : ℕ,
        (∀ D : Rule p, Canonical p D → PreStrong p D → ∀ (z : Space p.d) (j : ℤ),
          i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
            ENNReal.ofReal (q₀ / 5)) ∧
        ∃ K : T18C7Consts, K.a_f = K₀.a_f ∧ K.b_f = K₀.b_f ∧
          AHo / t18o17q Cga ^ t18o17n₀ M₀ ≤ K.Hm ∧ K.βm ≤ t18o17β Cga ∧
          ∀ (D : Rule p) (c : ℝ → ℝ) (ω : Distribution p.d) (z : Space p.d) (r : ℝ),
            Continuous (i11Metric D ω).val → 0 < r → 0 ≤ i11RawUnit p c r z ω →
            t18o17ShellWin (i11Metric D ω) Cga z r M₀ → ω ∈ c7OccEvent p D c K AHo z r := by
  obtain ⟨Cga, hC, hM⟩ := o17loc_marginal_label p hQ
  refine ⟨Cga, hC, fun K₀ => ?_⟩
  obtain ⟨ha, hab⟩ := o3c7_b_gt_a K₀ p.d
  obtain ⟨q₀, hq₀, hdense⟩ := t18pdb_denseWorking_of_locality p ha hab
  refine ⟨q₀, hq₀, hdense, fun AHo hAHo => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hM (q₀ / 5) (by positivity)
  refine ⟨M₀, hM₀, o17locRaise K₀ (AHo / t18o17q Cga ^ t18o17n₀ M₀) (t18o17β Cga)
    (t18o17β_pos hC), rfl, rfl, le_max_right _ _, min_le_right _ _, ?_⟩
  intro D c ω z r hval hr hu hwin
  exact o17loc_occ_of_shellWin hval hC hr hu hAHo hwin (le_max_right _ _) (min_le_right _ _)

end PositiveQMetric

end

#print axioms PositiveQMetric.o17loc_shellWinNullMeas_holds
#print axioms PositiveQMetric.o17loc_locality
#print axioms PositiveQMetric.o17loc_work_locality
#print axioms PositiveQMetric.o3c7o_holds
#print axioms PositiveQMetric.o17loc_marginal
#print axioms PositiveQMetric.o17loc_goodLevel_union
#print axioms PositiveQMetric.o17loc_occ_of_shellWin
#print axioms PositiveQMetric.o17loc_occ_of_work
#print axioms PositiveQMetric.o17loc_occ_ae
#print axioms PositiveQMetric.o17loc_order
