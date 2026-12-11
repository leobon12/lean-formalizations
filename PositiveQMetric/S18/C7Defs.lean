import PositiveQMetric.S18.O2C6Marg
import PositiveQMetric.S18.O17C6Occ
import PositiveQMetric.S18.AUDJ2Shell
import PositiveQMetric.S18.O11Event4Toy
import PositiveQMetric.S18.T18WorkR5
import PositiveQMetric.S17.B_21

/-!
# C7-Design, part 1: field 4's C7 constants, contract, arm class, environment, working predicate,
# occupation clause and label clauses (QAUDIT-9 §K)

The C6 plan (QAUDIT-9 §J) was refuted by AUD-J-2 (`audj2_c6_label_false`) and AUD-J-1: the label's
charged shell `[r, 2r]` lay between every contact (`ρ = 2r`) and the discount (Euclidean ball
`B(z, r)`), so insertion never used the profile. C7 restores the paper's radial order (3590–3600,
4401–4402, 4475):

  contacts at `ρ = 2r` → signed support in the open annulus `{r < ρ < 2r}` (reachable from the
  contacts) → untouched charged shell `[r/2, r]` and unit sphere `|· − z| = r` in the support's hole.

The ledger is charged on the untouched outer shell `[4r, 8r]` (ledger radius `4r`; its `hposf`,
`0 < f → ρ < 2r = (4r)/2`, holds). The survivor core is C6's retyped core (§J2) at
`rad := r/2`, `gm := 4`, `wm := 2·K.wm`.

Everything here is a definition or a short bridge to a landed theorem:
* `T18C7Consts`, `T18PDc3bModulusC7`, `t18CodeClassC7`, `T18C7Ctr`;
* `t18ArmEnvC7` (= O2C6-Marg's five-real `o2c6ArmEnv` at `ρc = 2`) and its marginal
  `c7_armEnv_marginal` from `o2c6_C6_mono`;
* `c7OccClause` (= O17C6-Occ's `t18o17_T18OccClauseInC6`) and its probability `c7_F4O17` from
  `t18o17_F4O17C6In_holds`, monotone in `Hm` (up) and `βm` (down);
* `t18WorkC7`; `C7LabelClauses` (the per-label clauses the C7 core and record add).

Report: `planning/reports/C7-Design.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. Constants -/

/-- **C7 constants.** As C6 (`T18O2C6Consts`), with four changes:
* `8 ≤ b_f` (was `2ρc < b_f`): the band, hence O3's domain `b = 64(√d b_f + 1)`, contains the outer
  charged shell `[4r, 8r]` (ledger charge);
* `h_mod` adds `βm ≤ 1` (the metric's Hölder exponent; O17's `βm` may always be decreased);
* `h_nondeg : ρc ≤ Hm ∧ ℓm ≤ Hm ρc` (AUD-J-1 2.3: matched to the unclocked first modulus
  `T18PDc3bModulus`'s; a radial collar crossing of clock `ℓm` is then in the class, `c7_radial_modulus`);
* `h_span : 0 < Λ' ∧ Λ' ≤ A'` (AUD-J-2 F-O11: `Λ' = −1` made the span clause `0 ≤ −u`). -/
structure T18C7Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af : 0 < a_f
  h_band : a_f < 1 / 2 ∧ ρc = 2 ∧ 8 ≤ b_f ∧ b_f ≤ wm
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm ∧ βm ≤ 1
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_nondeg : ρc ≤ Hm ∧ ℓm ≤ Hm * ρc
  h_thr : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : 0 < Λ' ∧ Λ' ≤ A'
  h_wm : 2 * ρc ≤ wm

theorem T18C7Consts.ρc_eq (K : T18C7Consts) : K.ρc = 2 := K.h_band.2.1

theorem T18C7Consts.wm_ge (K : T18C7Consts) : 8 ≤ K.wm := K.h_band.2.2.1.trans K.h_band.2.2.2

/-! ## §2. The arm class (one modulus form, AUD-J-1 2.3) -/

/-- **(13.16) in C7's form**: the paper's unclocked first modulus (verbatim the first inequality of
`T18PDc3bModulus`, `T18PDc3bR4.lean:103`) and the closed occupation condition at the start
(Def. 13.20, 3723–3727), in place of the global inverse modulus. -/
def T18PDc3bModulusC7 {d : ℕ} (H α β : ℝ) (code : S17.ArmCode (Space d)) : Prop :=
  (∀ s t : unitInterval, ‖code.1 t - code.1 s‖ ≤ H * |(t : ℝ) - s| ^ α) ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : unitInterval,
    (∀ s : unitInterval, s ≤ t → ‖code.1 s - code.1 0‖ ≤ δ) → (t : ℝ) * code.2 ≤ H * δ ^ β

/-- C7's class: as `t18CodeClassR` (`T18WorkR5.lean:78`) with `T18PDc3bModulusC7`. -/
def t18CodeClassC7 {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) :
    Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | T18PDc3bModulusC7 H α β (t18Rescale z r u PQ.1) ∧
        T18PDc3bModulusC7 H α β (t18Rescale z r u (t18pdc3bRev PQ.2)) ∧
        PQ.1.2 / u ∈ Icc ℓm ℓp ∧ PQ.2.2 / u ∈ Icc ℓm ℓp ∧
        range PQ.1.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)} ∧
        range PQ.2.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)}}

/-- The landed (13.16) form implies C7's: C7's class contains R5's (`t18CodeClassR`). -/
theorem c7_modulus_of_R4 {d : ℕ} {H α β : ℝ} (hβ : 0 < β) {code : S17.ArmCode (Space d)}
    (h : T18PDc3bModulus H α β code) (hH : 0 ≤ H) : T18PDc3bModulusC7 H α β code := by
  refine ⟨fun s t => (h s t).1, fun δ hδ _ t hball => ?_⟩
  have h2 := (h 0 t).2
  simp only [Set.Icc.coe_zero, sub_zero] at h2
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  rw [abs_of_nonneg ht0, mul_comm] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hH)
  exact Real.rpow_le_rpow (norm_nonneg _) (hball t le_rfl) hβ.le

theorem c7_classR_subset {d : ℕ} {z : Space d} {r u ρc H α β ℓm ℓp : ℝ} (hβ : 0 < β)
    (hH : 0 ≤ H) : t18CodeClassR z r u ρc H α β ℓm ℓp ⊆ t18CodeClassC7 z r u ρc H α β ℓm ℓp :=
  fun _ hPQ => ⟨c7_modulus_of_R4 hβ hPQ.1 hH, c7_modulus_of_R4 hβ hPQ.2.1 hH, hPQ.2.2⟩

/-! ## §3. The contract -/

/-- **The C7 contract** on one label datum at `(z, r)`: `T18C5Ctr` (`T18WorkR5.lean:91`) with
* `hsuppA` (new): the signed support lies in the open annulus `{r < ρ < ρc r}` — between the
  untouched hole (charged shell `[r/2, r]`, unit sphere `|· − z| = r`) and the contacts `ρ = ρc r`;
* `hWin` (C6): the window inside the collector ball;
* `hbuff`: the restoration buffers avoid `tsupport fL`. This is STRONGER than C5's `fL ≤ 0` on the
  buffers (disjointness gives `fL = 0` there), and it forces unweighted walls in every certificate
  (O1-Box F1, `o1box_c7hbuff_unweightedWall`). The adopted contract is O1-Box's `T18C7CtrR` (`fL ≤ 0`
  on the buffers; `T18C7Ctr.toR`; QAUDIT-9 §K′). Replacement routes in such a buffer run at weight
  `1` and their endpoints are safe (`c7_buffer_safe`);
* `hEl`: C7's class. -/
structure T18C7Ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (K : T18C7Consts) (θ : T18PDc3bArmData d)
    (z : Space d) (r : ℝ) (fL : Space d → ℝ) (UL : Set (Space d)) (c₁ : ℝ) : Prop where
  adm : θ.base.Admissible
  armAdm : T18D1R4ArmAdm θ
  band : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆
    {w | K.a_f * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ K.b_f * r}
  hf : θ.base.f = fL
  hU : θ.base.U = UL
  hc1 : θ.base.c1 = c₁
  hw : ∀ w, θ.base.w.toContinuousMap w = Real.exp (-ξ * fL w)
  hsupp : tsupport fL ⊆ θ.base.W ∩ θ.base.U
  hsuppA : tsupport fL ⊆ {w | r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < K.ρc * r}
  hWin : θ.base.W ⊆ {w | cubicalRadius (w - z) < K.ρc * r}
  hK : θ.K ⊆ θ.base.B
  hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0
  hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1
  hcollar : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K
  hdisj : Disjoint θ.A0 θ.A1
  hEl : θ.base.El = t18CodeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
  ha : θ.base.a = K.a' * c r
  hb : θ.base.b = K.b' * c r
  hA : θ.base.A = K.A' * c r
  hrI : θ.base.rInactive = ENNReal.ofReal (K.rI * c r)
  hrG : θ.base.rGeneral = ENNReal.ofReal (K.rG * c r)
  hWB : θ.base.W ⊆ θ.base.B
  hother : ∀ (n : ℕ) (j : Fin n), {w | K.wm * r < cubicalRadius (w - z)} ⊆ θ.base.other n j
  hbuff : ∀ k, Disjoint (θ.base.buffers k) (tsupport fL)

/-! ## §4. Environment and its marginal (O2C6, reused) -/

/-- **C7's arm environment**: O2C6-Marg's `o2c6ArmEnv` on the five reals of the record (two lower
bounds in the collar's internal metric `D[t18o2Col 2 z r]`; no diameter clause, no global
modulus — `t18o2_clauseI_singular_exit` does not apply). -/
def t18ArmEnvC7 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts) (z : Space p.d)
    (r : ℝ) (h : Distribution p.d) : Prop :=
  o2c6ArmEnv p D c K.ρc K.ℓp K.Hm K.αm K.ℓm z r h

/-- **O2 for C7, proved** (from `o2c6_C6_mono`): per `q₃`, constants `Hm₀ αm ℓm₀` such that every
C7 record with the same `ℓp αm`, `Hm ≥ Hm₀`, `ℓm ≤ ℓm₀` has `P(¬ env) ≤ q₃` at every `(z, r)`. -/
theorem c7_armEnv_marginal (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ℓp : ℝ}
    (hℓp : 0 < ℓp) :
    ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
      ∀ K : T18C7Consts, K.ℓp = ℓp → K.αm = αm → Hm₀ ≤ K.Hm → K.ℓm ≤ ℓm₀ →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ t18ArmEnvC7 p D c K z r h} ≤ ENNReal.ofReal q₃ := by
  intro q₃ hq₃
  obtain ⟨Hm₀, αm, ℓm₀, hH, hα0, hα1, hℓ, hℓp', hnd, hK⟩ :=
    o2c6_C6_mono p hQ hD hDpre hc hℓp q₃ hq₃
  refine ⟨Hm₀, αm, ℓm₀, hH, hα0, hα1, hℓ, hℓp', fun K hKℓp hKα hKH hKℓm r hr z => ?_⟩
  have hpow : 0 < ℓp ^ αm := Real.rpow_pos_of_pos hℓp _
  have hnd' : 2 < K.Hm * K.ℓp ^ K.αm := by
    rw [hKℓp, hKα]
    exact hnd.trans_le (mul_le_mul_of_nonneg_right hKH hpow.le)
  have h6 := hK (o2c6Consts K.Hm K.αm K.ℓm K.ℓp K.h_mod.1 K.h_mod.2.1 K.h_mod.2.2.1 K.h_clk.1
    K.h_clk.2 hnd') hKℓp hKα hKH hKℓm r hr z
  have hset : {h | ¬ t18ArmEnvC7 p D c K z r h} =
      {h | ¬ o2c6ArmEnvC6 p D c (o2c6Consts K.Hm K.αm K.ℓm K.ℓp K.h_mod.1 K.h_mod.2.1
        K.h_mod.2.2.1 K.h_clk.1 K.h_clk.2 hnd') z r h} := by
    simp only [t18ArmEnvC7, o2c6ArmEnvC6, K.ρc_eq]
    rfl
  rw [hset]
  exact h6

/-! ## §5. The occupation clause and its probability (O17, reused) -/

/-- **C7's occupation clause** = O17C6-Occ's corrected clause `t18o17_T18OccClauseInC6`, verbatim
on C7's constants (inner part of the collar `2r ≤ ρ ≤ 5r/2`, two-sided closed occupation). -/
def c7OccClause (p : Parameters) (c : ℝ → ℝ) (K : T18C7Consts) (z : Space p.d) (r : ℝ)
    (ω : Distribution p.d) (P : ℝ → Space p.d) (L : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 L, P τ ∈ t18o2Col K.ρc z r → cubicalRadius (P τ - z) ≤ 5 * r / 2 →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    (∀ t ∈ Icc τ L, (∀ s ∈ Icc τ t, ‖P s - P τ‖ ≤ δ * r) →
        t - τ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm) ∧
    (∀ t ∈ Icc 0 τ, (∀ s ∈ Icc t τ, ‖P s - P τ‖ ≤ δ * r) →
        τ - t ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm)

/-- The event of O17 at C7's constants (the geodesics' hypotheses exactly as in
`t18o17_T18F4O17C6In`). -/
def c7OccEvent (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts) (AH : ℝ)
    (z : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {ω | ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
      ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
      (∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * r →
        cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ AH * i11RawUnit p c r z ω) →
      R / 16 < cubicalRadius ((Q 0 : Space p.d) - z) → R / 16 < cubicalRadius ((Q L : Space p.d) - z) →
      4 * r < cubicalRadius ((Q 0 : Space p.d) - z) → 4 * r < cubicalRadius ((Q L : Space p.d) - z) →
      (∀ w : Space p.d, cubicalRadius (w - z) ≤ 4 * r → w ∈ cappedConstraint (0 : Space p.d) R) →
      c7OccClause p c K z r ω (fun τ => (Q τ : Space p.d)) L}

/-- A C6-shaped record carrying prescribed `Hm βm` (for the bridge to O17C6-Occ). -/
def c7ToO17 (Hm βm : ℝ) (hH : 0 < Hm) (hβ : 0 < βm) : t18o17_T18C6Consts where
  a_f := 1 / 4
  b_f := 5
  ρc := 2
  Hm := Hm
  αm := 1
  βm := βm
  ℓm := 3 / Hm
  ℓp := 3 / Hm
  a' := 1
  b' := 1
  A' := 1
  rI := 1
  rG := 1
  Λ' := 1
  wm := 5
  h_af := by norm_num
  h_band := by norm_num
  h_mod := ⟨hH, one_pos, le_rfl, hβ⟩
  h_clk := ⟨by positivity, le_rfl⟩
  h_nondeg := by rw [Real.rpow_one, mul_div_cancel₀ _ hH.ne']; norm_num
  h_thr := by norm_num
  h_span := le_rfl
  h_wm := by norm_num

/-- The clause is monotone: larger `Hm`, smaller `βm` (for `δ ≤ 1`), same `ρc`. -/
theorem c7_occClause_of_o17 {p : Parameters} {c : ℝ → ℝ} (hc : ∀ r, 0 < r → 0 < c r)
    {K6 : t18o17_T18C6Consts} {K : T18C7Consts} (hρ : K6.ρc = 2) (hH : K6.Hm ≤ K.Hm)
    (hβ : K.βm ≤ K6.βm) (hK6H : 0 ≤ K6.Hm) {z : Space p.d} {r : ℝ} (hr : 0 < r)
    {ω : Distribution p.d} {P : ℝ → Space p.d} {L : ℝ}
    (h : t18o17_T18OccClauseInC6 p c K6 z r ω P L) : c7OccClause p c K z r ω P L := by
  intro τ hτ hcol hin δ hδ hδ1
  have hcol' : P τ ∈ t18o2Col K6.ρc z r := by rw [hρ, ← K.ρc_eq]; exact hcol
  obtain ⟨h1, h2⟩ := h τ hτ hcol' hin δ hδ hδ1
  have hu : 0 ≤ i11RawUnit p c r z ω :=
    mul_nonneg (hc r hr).le (Real.exp_pos _).le
  have hmono : K6.Hm * i11RawUnit p c r z ω * δ ^ K6.βm ≤
      K.Hm * i11RawUnit p c r z ω * δ ^ K.βm := by
    have hp1 : δ ^ K6.βm ≤ δ ^ K.βm := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hβ
    have hp0 : 0 ≤ δ ^ K6.βm := Real.rpow_nonneg hδ.le _
    calc K6.Hm * i11RawUnit p c r z ω * δ ^ K6.βm
        ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K6.βm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH hu) hp0
      _ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg (hK6H.trans hH) hu)
  exact ⟨fun t ht hb => (h1 t ht hb).trans hmono, fun t ht hb => (h2 t ht hb).trans hmono⟩

/-- **O17 for C7, proved** (from `t18o17_F4O17C6In_holds`): per `AH` and `q₅`, constants
`Hm₀ βm₀` such that every C7 record with `Hm ≥ Hm₀` and `βm ≤ βm₀` has the occupation clause at
`(z, r)` for every admissible geodesic, outside probability `q₅`. -/
theorem c7_F4O17 (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (c : ℝ → ℝ) (hc : I11RescalingProfile p D c) (AH : ℝ) (hAH : 0 < AH)
    (q₅ : ℝ) (hq₅ : 0 < q₅) :
    ∃ Hm₀ βm₀ : ℝ, 0 < Hm₀ ∧ 0 < βm₀ ∧ ∀ K : T18C7Consts, Hm₀ ≤ K.Hm → K.βm ≤ βm₀ →
      ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p (c7OccEvent p D c K AH z r)ᶜ ≤ ENNReal.ofReal q₅ := by
  obtain ⟨Hm, βm, hHm, hβm, hO⟩ := t18o17_F4O17C6In_holds p hQ hD hDpre c hc AH hAH q₅ hq₅
  refine ⟨Hm, βm, hHm, hβm, fun K hKH hKβ r hr z => ?_⟩
  have hcpos : ∀ r, 0 < r → 0 < c r := fun r hr => (hc r hr).1
  refine le_trans (measure_mono ?_) (hO (c7ToO17 Hm βm hHm hβm) rfl rfl rfl r hr z)
  intro ω hω
  show ¬ _
  intro hall
  apply hω
  intro R L Qp hg hu hspan h0 hL h0' hL' hbox
  exact c7_occClause_of_o17 hcpos rfl hKH hKβ hHm.le hr
    (hall R L Qp hg hu hspan h0 hL h0' hL' hbox)

/-- **O17's measurability, discharged for the consumer**: any bad event of outer probability
`≤ q` sits in a measurable event of the same bound (`toMeasurable`); the labels of a record form a
finite grid (`t18ChainGridD`), so per-label hulls suffice for the counting sums. -/
theorem c7_measurableHull {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω)
    {q : ℝ≥0∞} (h : μ S ≤ q) : ∃ T, MeasurableSet T ∧ S ⊆ T ∧ μ T ≤ q :=
  ⟨toMeasurable μ S, measurableSet_toMeasurable μ S, subset_toMeasurable μ S,
    by rw [measure_toMeasurable]; exact h⟩

/-! ## §6. The working predicate -/

/-- **Field 4's working predicate, C7** (label `(z, j)`, radius `r = 64^{j+1}`): R4-a's event and
C7's environment (as `t18o3_WorkR5W`), the inner charged shell's crossing `[r/2, r]` (the core's
`hlow` at `rad = r/2`) and the outer charged shell's crossing `[4r, 8r]` (the ledger's `hlow` at
radius `4r`), both in label units `u = i11RawUnit p c r z h`. -/
def t18WorkC7 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    Prop :=
  (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k) ∧
        t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
    (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)

/-! ## §7. The per-label clauses of the C7 core and record -/

/-- **The C7 label clauses at one label `(z, r)` and one realization** (metric `D`, path `P` on
`[0, L]`, profile `f`): exactly the per-label fields of C6's retyped core (§J2) at
`rad := r/2`, `gm := 4`, `wm := 2·wm`, plus the C7 record's support and outer-shell clauses, plus the
geodesic facts that refuted C6 (`hspeed`, `hgeo`).
Fields, in the core's names:
* `hsuppA` (contract) ⇒ core `hsuppf` (`tsupport ⊆ {ρ < gm·rad = 2r}`) and ledger `hposf`;
* `hxfar`/`hyfar` = core's `2·gm·rad = 4r` (= O17's ends);
* `hvisit` = core's `ρ < rad/2 = r/4`;
* `hlow` = core's `hlow` at `rad = r/2` (shell `[r/2, r]`), `hlowO` = ledger's at `4r`;
* `hins` = core's `hinsE ∘ heligD` (far-gap entrance, contact ball `s18CBall z (gm·rad) = s18CBall z
  (2r)`, connector ball `s18CBall z (wm·r)`), with `hmcharge : aI ≤ m`. -/
structure C7LabelClauses {d : ℕ} (D : ExtMetric (Space d)) (ξ : ℝ) (f : Space d → ℝ)
    (z : Space d) (r wm m mO aI : ℝ) (P : ℝ → Space d) (L τ₀ : ℝ) : Prop where
  hr : 0 < r
  hξ : 0 ≤ ξ
  hwm : 8 ≤ wm
  hL : 0 < L
  hsuppA : tsupport f ⊆ {w | r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < 2 * r}
  hxfar : 4 * r < cubicalRadius (P 0 - z)
  hyfar : 4 * r < cubicalRadius (P L - z)
  hτ₀ : τ₀ ∈ Icc 0 L
  hvisit : cubicalRadius (P τ₀ - z) < r / 2 / 2
  hlow : MiddleShellLowerCrossing D z (r / 2) m
  hlowO : MiddleShellLowerCrossing D z (4 * r) mO
  hm : 0 < m
  hmO : 0 < mO
  haI : 0 < aI
  hmcharge : aI ≤ m
  hins : ∀ τ ∈ Ioo 0 L, P τ ∈ s18CBall z (4 * (r / 2)) → ∀ σ, 0 ≤ σ → σ < τ →
    2 * 4 * (r / 2) ≤ cubicalRadius (P σ - z) →
    (∀ s ∈ Ico σ τ, P s ∉ s18CBall z (4 * (r / 2))) →
    D.weightedDistOn (fun w => Real.exp (-ξ * f w)) (s18CBall z (2 * wm * (r / 2)))
      (P τ, P (s18pdLastVisit P L (s18CBall z (4 * (r / 2))))) < ENNReal.ofReal (aI / 2)
  hPc : Continuous P
  hspeed : ∀ s t : ℝ, s ≤ t → D (P s, P t) ≤ ENNReal.ofReal (t - s)
  hgeo : ∀ s t : ℝ, s ≤ t → ENNReal.ofReal (t - s) ≤
    D.weightedDistOn (fun _ => 1) (s18CBall z (2 * wm * (r / 2))) (P s, P t)

end PositiveQMetric

end

#print axioms PositiveQMetric.c7_modulus_of_R4
#print axioms PositiveQMetric.c7_classR_subset
#print axioms PositiveQMetric.c7_armEnv_marginal
#print axioms PositiveQMetric.c7_occClause_of_o17
#print axioms PositiveQMetric.c7_F4O17
#print axioms PositiveQMetric.c7_measurableHull
