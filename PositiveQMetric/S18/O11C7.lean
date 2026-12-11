import PositiveQMetric.S18.O12C7
import PositiveQMetric.S18.C7CoreObligations
import PositiveQMetric.S18.C7Rev2
import PositiveQMetric.S18.T18PDc3c

/-!
# O11C7: field 4's obligation O11 at C7 — the survivor's outputs lie in event 4
# (QAUDIT-9 §K5 item 5, §K′3 item 7, corrected by §L2 / ruling Q65 and ruling Q67)

The mesoscopic chain of §L2: a record constant `ν ∈ (0, 1)` and the depth `c7Nν ε ν =
⌈ν log₆₄ ε⁻¹⌉₊` replace `N₀`; the recurrence coefficient satisfies (D) `εc/(1+εc) ≤
64^{−(B₀+2)/(1−ν)}`. Ruling Q67 (AUD-KS-2 F1, F2): §L2's per-`S0` separation (S) is **dropped** — the
conclusion is stated for the **allowed** subsets `Z` at `Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR`
(the k-subsets the paper separates, 4423–4426) — and the chain premise (C) is in the **per-centre**
form: a fixed chain centre `x'` within `r_i` of the label centre, with the chain environment at `x'`
and a dense unit comparison `u(r_i, x') ≤ Ku·u(r_i, z_i)`. Non-interleaving needs one more builder
premise, the untouched escape shell (E); its producer is the named open obligation `T18F4EscC7`.

Contents (all deterministic except the typechecked statement `T18F4EscC7`):
* §1 geometry: `o11c7_untouched_range`, **`c7_untouched`** (§L2's statement, allowed subsets),
  `o11c7_sep_of_allowed`, the per-centre forms `o11c7_untouched_range_at`, `c7_untouched_at`,
  `o11c7_profileSum_abs_le` (`|F_Z| ≤ fb` on allowed subsets), `o11c7_mesoRadius_le2`,
  `o11c7_closure_sub`;
* §2 the depth: `o11c7_depth_ge`, `o11c7_pow_le`, `o11c7_terminal`;
* §3 the span at one realization: `o11c7_span_at` (the O8 engine on the discounted common path,
  `t18sa_commonUnitPath_coreSpan_ann`);
* §4 crossing times and non-interleaving: `o11c7_unitPath_facts`, `o11c7_cross_time`,
  `o11c7_nonInterleave`;
* §5 the span event at one realization: `o11c7_len_le`, `o11c7_spanEvent_at`;
* §6 the gate: the C7 builder premise `T18CoreBuilderPremC7b`, `t18PremC7b`, the allowed-subset span
  event `T18SurvivorSpanEventC7A` (+ `.mono`), **`T18F4O11C7b`** and its proof **`t18F4_o11C7b`**;
* §7 event 4 at C7 (C7-Core's `i11FullOutputEvent7` at `radX = 4·radR`): `o11c7_event4_at`, `T18SurvivorEvent4C7A`, `T18F4O11C7E4b`,
  `t18F4_o11C7E4b`;
* §8 the bridge to O12C7 on allowed subsets: `o11c7_coreSpanAt_allowed`, `T18DiscountedSpanInputC7A`,
  `t18F4_o12C7A`;
* §9 the open producer of (E): `T18F4EscC7` (statement only);
* §10 the relation to C7-Core's pre-Q67 `T18F4O11C7` (`C7CoreObligations.lean`):
  `o11c7_allowed_of_sep`, `o11c7_spanEventC7_of_A`, `o11c7_premb_of_landed`, `o11c7_sep_of_landed`,
  `o11c7_landed_of_b`.

Names: C7-Core landed `T18CoreBuilderPremC7` and `T18F4O11C7` (pre-Q67, with (S)); this file's
corrected forms carry a `b` suffix (`T18CoreBuilderPremC7b`, `t18PremC7b`, `T18F4O11C7b`,
`T18F4O11C7E4b`).

Report: `planning/reports/O11C7.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. Geometry: the untouched chain -/

/-- A point outside the open box of radius `s > 0` has cubical radius `≥ s`. -/
theorem o11c7_le_rad_of_not_mem_obox {d : ℕ} {x w : Space d} {s : ℝ} (hs : 0 < s)
    (hw : w ∉ HigherDimLFPP.DGZ.obox x s) : s ≤ cubicalRadius (w - x) := by
  by_contra h
  exact hw ((t18sd_mem_obox_iff hs).mpr (not_le.mp h))

/-- Membership in a closed annular box, in cubical radii. -/
theorem o11c7_mem_annulus {d : ℕ} {x w : Space d} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hw : w ∈ S15.annulusBox x a b) : a ≤ cubicalRadius (w - x) ∧ cubicalRadius (w - x) ≤ b :=
  ⟨o11c7_le_rad_of_not_mem_obox ha hw.2, (t18pdc3a_mem_cbox_iff hb).mp hw.1⟩

/-- A label strictly below the window level has radius at most `t18MesoRadius / 256`. -/
theorem o11c7_rad_le_meso {R : ℝ} {N : ℕ} {j : ℤ} (hj : j + 1 < t18MesoLevel R N) :
    256 * (64 : ℝ) ^ (j + 1) ≤ t18MesoRadius R N := by
  unfold t18MesoRadius
  have h : (64 : ℝ) ^ (j + 1 + 1) ≤ (64 : ℝ) ^ (t18MesoLevel R N) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0), zpow_one] at h
  linarith

/-- **The output profile vanishes on the label's untouched radial range** `4r ≤ ρ ≤ t18MesoRadius`
(deterministic): the label's own bump lies in `{r < ρ < 2r}` (`hsuppA`); another label `i'` of `Z`
has its bump within `2r_{i'} ≤ t18MesoRadius/128` of `z_{i'}`, and (S) puts `z_{i'}` at distance
`≥ 2·t18MesoRadius + εR` from `z_i`. -/
theorem o11c7_untouched_range {d : ℕ} [DecidableEq (T18C4Lab d)]
    (f : T18C4Lab d → Space d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (Z : Finset (T18C4Lab d)) (Fz : C(Space d, ℝ)) (hF : ∀ w, Fz w = ∑ i ∈ Z, f i w)
    {R ε : ℝ} {N : ℕ} (hεR : 0 ≤ ε * R)
    (hlev : ∀ i ∈ Z, i.2.1 + 1 < t18MesoLevel R N)
    (hsep : ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      2 * t18MesoRadius R N + ε * R ≤ cubicalRadius (i.1 - i'.1))
    (i : T18C4Lab d) (hi : i ∈ Z) :
    ∀ w, 4 * t18c4radR i ≤ cubicalRadius (w - i.1) →
      cubicalRadius (w - i.1) ≤ t18MesoRadius R N → Fz w = 0 := by
  intro w hw1 hw2
  rw [hF]
  refine Finset.sum_eq_zero fun i' hi' => ?_
  by_contra hne
  have hsup : w ∈ tsupport (f i') := subset_tsupport _ (Function.mem_support.mpr hne)
  have hA := hsuppA i' hsup
  simp only [mem_setOf_eq, t18c4zR] at hA
  have hr' : 0 < t18c4radR i' := t18c4radR_pos i'
  by_cases hii : i' = i
  · subst hii
    linarith [hA.2]
  · have hm := o11c7_rad_le_meso (hlev i' hi')
    have hs := hsep i hi i' hi' (Ne.symm hii)
    have h3 := cubicalRadius_sub_le i.1 w i'.1
    rw [cubicalRadius_sub_comm i.1 w] at h3
    have hrr : t18c4radR i' = (64 : ℝ) ^ (i'.2.1 + 1) := rfl
    have hmpos : 0 < t18MesoRadius R N := by unfold t18MesoRadius; positivity
    linarith [hA.2]

/-- **`c7_untouched`** (QAUDIT-9 §L2, statement verbatim up to the binders it needs): for an allowed
subset `Z` of `S0` at the forbidden radius `Hsep = 2·t18MesoRadius R N + εR` (so the selected labels
are pairwise `≥ Hsep` apart), every chain annulus `annulusBox z_i (4·64^l) (4·64^{l+1})`,
`i.2.1 + 1 ≤ l < t18MesoLevel R N`, of a selected label is untouched by the output profile `F_Z`.
Inputs: `hsuppA` (the record's support clause), the levels strictly below the window (O13C7's (C)),
`εR ≥ 0`. At C7, `N := c7Nν ε ν`. -/
theorem c7_untouched {d : ℕ} [DecidableEq (T18C4Lab d)]
    (f : T18C4Lab d → Space d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (S0 Z : Finset (T18C4Lab d)) (Fz : C(Space d, ℝ)) (hF : ∀ w, Fz w = ∑ i ∈ Z, f i w)
    {R ε : ℝ} {N : ℕ} (hεR : 0 ≤ ε * R)
    (hlev : ∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R N)
    (hZ : S18AllowedSubset S0 (s18Forbidden S0 t18c4zR (2 * t18MesoRadius R N + ε * R)) Z)
    (i : T18C4Lab d) (hi : i ∈ Z) :
    ∀ l : ℤ, i.2.1 + 1 ≤ l → l < t18MesoLevel R N →
      ∀ w ∈ S15.annulusBox i.1 (4 * (64 : ℝ) ^ l) (4 * (64 : ℝ) ^ (l + 1)), Fz w = 0 := by
  have hsep : ∀ a ∈ Z, ∀ a' ∈ Z, a ≠ a' →
      2 * t18MesoRadius R N + ε * R ≤ cubicalRadius (a.1 - a'.1) := by
    intro a ha a' ha' hne
    have h := hZ.2 a ha a' ha' hne
    simp only [s18Forbidden, Finset.mem_filter, not_and, not_lt] at h
    have h2 := h (hZ.1 ha')
    simp only [t18c4zR] at h2
    rwa [cubicalRadius_sub_comm] at h2
  intro l hl1 hl2 w hw
  have h64 : (0 : ℝ) < (64 : ℝ) ^ l := zpow_pos (by norm_num) _
  obtain ⟨hw1, hw2⟩ := o11c7_mem_annulus (by positivity) (by positivity) hw
  refine o11c7_untouched_range f hsuppA Z Fz hF hεR (fun a ha => hlev a (hZ.1 ha)) hsep i hi w ?_ ?_
  · have : (64 : ℝ) ^ (i.2.1 + 1) ≤ (64 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hl1
    have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
    linarith
  · have : (64 : ℝ) ^ (l + 1) ≤ (64 : ℝ) ^ (t18MesoLevel R N) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    unfold t18MesoRadius
    linarith

/-- An allowed subset at `Hsep` is pairwise `Hsep`-separated. -/
theorem o11c7_sep_of_allowed {d : ℕ} [DecidableEq (T18C4Lab d)] {S0 Z : Finset (T18C4Lab d)}
    {Hsep : ℝ} (hZ : S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z) :
    ∀ a ∈ Z, ∀ a' ∈ Z, a ≠ a' → Hsep ≤ cubicalRadius (a.1 - a'.1) := by
  intro a ha a' ha' hne
  have h := hZ.2 a ha a' ha' hne
  simp only [s18Forbidden, Finset.mem_filter, not_and, not_lt] at h
  have h2 := h (hZ.1 ha')
  simp only [t18c4zR] at h2
  rwa [cubicalRadius_sub_comm] at h2

/-- **The untouched radial range at a nearby chain centre** (deterministic; the per-centre form of
`o11c7_untouched_range`, QAUDIT-9 ruling Q67 (i)): for a chain centre `x'` within `r_i` of the label
centre, the output profile vanishes on `4r_i ≤ ρ(· − x') ≤ t18MesoRadius`. The own bump lies within
`2r_i + r_i < 4r_i` of `x'`; another selected bump would put two selected centres within
`t18MesoRadius + r_i + 2r_{i'} < 2·t18MesoRadius` of each other. -/
theorem o11c7_untouched_range_at {d : ℕ} [DecidableEq (T18C4Lab d)]
    (f : T18C4Lab d → Space d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (Z : Finset (T18C4Lab d)) (Fz : C(Space d, ℝ)) (hF : ∀ w, Fz w = ∑ i ∈ Z, f i w)
    {R ε : ℝ} {N : ℕ} (hεR : 0 ≤ ε * R)
    (hlev : ∀ i ∈ Z, i.2.1 + 1 < t18MesoLevel R N)
    (hsep : ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      2 * t18MesoRadius R N + ε * R ≤ cubicalRadius (i.1 - i'.1))
    (i : T18C4Lab d) (hi : i ∈ Z) (x' : Space d) (hx' : cubicalRadius (i.1 - x') ≤ t18c4radR i) :
    ∀ w, 4 * t18c4radR i ≤ cubicalRadius (w - x') →
      cubicalRadius (w - x') ≤ t18MesoRadius R N → Fz w = 0 := by
  intro w hw1 hw2
  rw [hF]
  refine Finset.sum_eq_zero fun i' hi' => ?_
  by_contra hne
  have hsup : w ∈ tsupport (f i') := subset_tsupport _ (Function.mem_support.mpr hne)
  have hA := hsuppA i' hsup
  simp only [mem_setOf_eq, t18c4zR] at hA
  have hr' : 0 < t18c4radR i' := t18c4radR_pos i'
  have hm := o11c7_rad_le_meso (hlev i hi)
  have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
  have h1 := cubicalRadius_sub_le w i.1 x'
  by_cases hii : i' = i
  · subst hii
    linarith [hA.2]
  · have hm' := o11c7_rad_le_meso (hlev i' hi')
    have hrr' : t18c4radR i' = (64 : ℝ) ^ (i'.2.1 + 1) := rfl
    have hs := hsep i hi i' hi' (Ne.symm hii)
    have h2 := cubicalRadius_sub_le i.1 x' i'.1
    have h3 := cubicalRadius_sub_le x' w i'.1
    rw [cubicalRadius_sub_comm x' w] at h3
    have hmpos : 0 < t18MesoRadius R N := by unfold t18MesoRadius; positivity
    linarith [hA.2]

/-- **`c7_untouched` at a nearby chain centre** (the per-centre form, ruling Q67 (i)): for an allowed
subset `Z` at `Hsep = 2·t18MesoRadius R N + εR`, a selected label `i` and a chain centre `x'` with
`ρ(z_i − x') ≤ r_i`, every chain annulus `annulusBox x' (4·64^l) (4·64^{l+1})`,
`i.2.1 + 1 ≤ l < t18MesoLevel R N`, is untouched by `F_Z`. At `x' = z_i` this is `c7_untouched`. -/
theorem c7_untouched_at {d : ℕ} [DecidableEq (T18C4Lab d)]
    (f : T18C4Lab d → Space d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (S0 Z : Finset (T18C4Lab d)) (Fz : C(Space d, ℝ)) (hF : ∀ w, Fz w = ∑ i ∈ Z, f i w)
    {R ε : ℝ} {N : ℕ} (hεR : 0 ≤ ε * R)
    (hlev : ∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R N)
    (hZ : S18AllowedSubset S0 (s18Forbidden S0 t18c4zR (2 * t18MesoRadius R N + ε * R)) Z)
    (i : T18C4Lab d) (hi : i ∈ Z) (x' : Space d) (hx' : cubicalRadius (i.1 - x') ≤ t18c4radR i) :
    ∀ l : ℤ, i.2.1 + 1 ≤ l → l < t18MesoLevel R N →
      ∀ w ∈ S15.annulusBox x' (4 * (64 : ℝ) ^ l) (4 * (64 : ℝ) ^ (l + 1)), Fz w = 0 := by
  intro l hl1 hl2 w hw
  have h64 : (0 : ℝ) < (64 : ℝ) ^ l := zpow_pos (by norm_num) _
  obtain ⟨hw1, hw2⟩ := o11c7_mem_annulus (by positivity) (by positivity) hw
  refine o11c7_untouched_range_at f hsuppA Z Fz hF hεR (fun a ha => hlev a (hZ.1 ha))
    (o11c7_sep_of_allowed hZ) i hi x' hx' w ?_ ?_
  · have : (64 : ℝ) ^ (i.2.1 + 1) ≤ (64 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hl1
    have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
    linarith
  · have : (64 : ℝ) ^ (l + 1) ≤ (64 : ℝ) ^ (t18MesoLevel R N) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    unfold t18MesoRadius
    linarith

/-- **The output profile is bounded by `fb` on an allowed subset** (deterministic): two selected
bumps never overlap (their centres are `≥ 2·t18MesoRadius` apart, their radii `≤ t18MesoRadius/128`),
so `|F_Z| = |f_i|` or `0` at each point. -/
theorem o11c7_profileSum_abs_le {d : ℕ} [DecidableEq (T18C4Lab d)]
    (f : T18C4Lab d → Space d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    {fb : ℝ} (hfb : ∀ i w, |f i w| ≤ fb) (hfb0 : 0 ≤ fb)
    (Z : Finset (T18C4Lab d)) {R ε : ℝ} {N : ℕ} (hεR : 0 ≤ ε * R)
    (hlev : ∀ i ∈ Z, i.2.1 + 1 < t18MesoLevel R N)
    (hsep : ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      2 * t18MesoRadius R N + ε * R ≤ cubicalRadius (i.1 - i'.1)) (w : Space d) :
    |∑ i ∈ Z, f i w| ≤ fb := by
  by_cases hex : ∃ i ∈ Z, f i w ≠ 0
  · obtain ⟨i, hi, hne⟩ := hex
    rw [Finset.sum_eq_single i]
    · exact hfb i w
    · intro i' hi' hii
      by_contra hne'
      have hA := hsuppA i (subset_tsupport _ (Function.mem_support.mpr hne))
      have hA' := hsuppA i' (subset_tsupport _ (Function.mem_support.mpr hne'))
      simp only [mem_setOf_eq, t18c4zR] at hA hA'
      have hm := o11c7_rad_le_meso (hlev i hi)
      have hm' := o11c7_rad_le_meso (hlev i' hi')
      have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
      have hrr' : t18c4radR i' = (64 : ℝ) ^ (i'.2.1 + 1) := rfl
      have hs := hsep i hi i' hi' (Ne.symm hii)
      have h1 := cubicalRadius_sub_le i.1 w i'.1
      rw [cubicalRadius_sub_comm i.1 w] at h1
      have hmpos : 0 < t18MesoRadius R N := by unfold t18MesoRadius; positivity
      linarith [hA.2, hA'.2]
    · intro h; exact absurd hi h
  · push Not at hex
    rw [Finset.sum_eq_zero hex, abs_zero]
    exact hfb0

/-- For `N ≥ 2` the window radius is at most `R/1024` (`c7r_mesoRadius_le` at depth two). -/
theorem o11c7_mesoRadius_le2 {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N) :
    t18MesoRadius R N ≤ R / 1024 := by
  unfold t18MesoRadius t18MesoLevel
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hfl : (64 : ℝ) ^ (⌊Real.logb 64 R⌋ : ℤ) ≤ R := by
    have h1 : (64 : ℝ) ^ (⌊Real.logb 64 R⌋ : ℤ) = (64 : ℝ) ^ ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) :=
      (Real.rpow_intCast 64 _).symm
    rw [h1]
    calc (64 : ℝ) ^ ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) ≤ (64 : ℝ) ^ (Real.logb 64 R) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = R := Real.rpow_logb h64 (by norm_num) hR
  have hN' : (64 : ℝ) ^ 2 ≤ (64 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  rw [zpow_sub₀ h64.ne', zpow_natCast]
  have hpos : (0 : ℝ) < (64 : ℝ) ^ N := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 1024)]
  nlinarith [zpow_pos h64 (⌊Real.logb 64 R⌋ : ℤ)]

/-- The closure of a set inside an open cubical ball lies in the closed one. -/
theorem o11c7_closure_sub {d : ℕ} {W : Set (Space d)} {z : Space d} {a : ℝ}
    (hW : W ⊆ {w | cubicalRadius (w - z) < a}) :
    closure W ⊆ {w | cubicalRadius (w - z) ≤ a} :=
  closure_minimal (fun w hw => show cubicalRadius (w - z) ≤ a from le_of_lt (hW hw))
    (isClosed_le (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
      continuous_const)

/-! ## §2. The depth and the terminal term -/

/-- **The depth of the mesoscopic chain below a label of the window** (deterministic): for
`0 < ε < 1`, `0 ≤ ν`, `R > 0` and a label radius `64^{j+1} ≤ εR`, the chain from
`t18MesoLevel R (c7Nν ε ν)` down to `j + 1` has at least `(1 − ν)·log₆₄ ε⁻¹ − 3` shells
(in fact `> (1 − ν)·log₆₄ ε⁻¹ − 2`). -/
theorem o11c7_depth_ge {ε ν R : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν0 : 0 ≤ ν) (hR : 0 < R)
    {j : ℤ} (hr : (64 : ℝ) ^ (j + 1) ≤ ε * R) :
    (1 - ν) * Real.logb 64 ε⁻¹ - 3 ≤
      ((t18MesoLevel R (c7Nν ε ν) - (j + 1)).toNat : ℝ) := by
  set Lε := Real.logb 64 ε⁻¹ with hLε
  have hL : 0 < Lε := Real.logb_pos (by norm_num) ((one_lt_inv₀ hε).mpr hε1)
  have hN : ((c7Nν ε ν : ℕ) : ℝ) < ν * Lε + 1 := by
    unfold c7Nν; exact Nat.ceil_lt_add_one (mul_nonneg hν0 hL.le)
  have hfl : Real.logb 64 R - 1 < ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
  have hj : ((j + 1 : ℤ) : ℝ) ≤ Real.logb 64 R - Lε := by
    have h1 : ((j + 1 : ℤ) : ℝ) ≤ Real.logb 64 (ε * R) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (mul_pos hε hR), Real.rpow_intCast]
      exact hr
    rw [Real.logb_mul hε.ne' hR.ne'] at h1
    have h2 : Real.logb 64 ε = -Lε := by rw [hLε, Real.logb_inv]; ring
    linarith
  have hz : (((t18MesoLevel R (c7Nν ε ν) - (j + 1) : ℤ)) : ℝ) ≤
      (((t18MesoLevel R (c7Nν ε ν) - (j + 1)).toNat : ℤ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  have hcast : (((t18MesoLevel R (c7Nν ε ν) - (j + 1) : ℤ)) : ℝ) =
      ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) - ((c7Nν ε ν : ℕ) : ℝ) - ((j + 1 : ℤ) : ℝ) := by
    unfold t18MesoLevel; push_cast; ring
  rw [hcast] at hz
  have hz' : (((t18MesoLevel R (c7Nν ε ν) - (j + 1)).toNat : ℤ) : ℝ) =
      ((t18MesoLevel R (c7Nν ε ν) - (j + 1)).toNat : ℝ) := by norm_cast
  rw [hz'] at hz
  nlinarith

/-- **With (D), the recurrence's terminal coefficient is `≤ 64^{3κ} ε^{B₀+2}`**, `κ = (B₀+2)/(1−ν)`,
at any depth `n ≥ (1 − ν)·log₆₄ ε⁻¹ − 3`. -/
theorem o11c7_pow_le {qq ε ν B₀ : ℝ} {n : ℕ} (hε : 0 < ε) (hν1 : ν < 1) (hB₀ : 0 ≤ B₀)
    (hq0 : 0 ≤ qq) (hD : qq ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))))
    (hn : (1 - ν) * Real.logb 64 ε⁻¹ - 3 ≤ (n : ℝ)) :
    qq ^ n ≤ (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (B₀ + 2) := by
  set κ := (B₀ + 2) / (1 - ν) with hκ
  have h1ν : 0 < 1 - ν := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) h1ν.le
  have h1 : qq ^ n ≤ ((64 : ℝ) ^ (-κ)) ^ n := pow_le_pow_left₀ hq0 hD n
  have h2 : ((64 : ℝ) ^ (-κ)) ^ n = (64 : ℝ) ^ (-κ * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h3 : -κ * (n : ℝ) ≤ 3 * κ - (B₀ + 2) * Real.logb 64 ε⁻¹ := by
    have hκm : κ * (1 - ν) = B₀ + 2 := by rw [hκ]; field_simp
    nlinarith
  have h4 : (64 : ℝ) ^ (-κ * (n : ℝ)) ≤ (64 : ℝ) ^ (3 * κ - (B₀ + 2) * Real.logb 64 ε⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  have h5 : (64 : ℝ) ^ (3 * κ - (B₀ + 2) * Real.logb 64 ε⁻¹) =
      (64 : ℝ) ^ (3 * κ) * ε ^ (B₀ + 2) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    congr 1
    rw [show -((B₀ + 2) * Real.logb 64 ε⁻¹) = Real.logb 64 ε⁻¹ * (-(B₀ + 2)) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε),
      Real.inv_rpow hε.le, Real.rpow_neg hε.le, inv_inv]
  calc qq ^ n ≤ ((64 : ℝ) ^ (-κ)) ^ n := h1
    _ = (64 : ℝ) ^ (-κ * (n : ℝ)) := h2
    _ ≤ _ := h4
    _ = _ := h5

/-- **Absorbing the terminal term** (deterministic): with `q^n ≤ c₃ ε^{B₀+2}`, a path length
`T ≤ e^{ξ fb}·max(M·S, 0)`, the smallness `c₃ ε² e^{ξ fb} M ≤ 1/2`, the bin `ε^{B₀}/2 ≤ q_b` and the
unit range `q_b S ≤ u`: `q^n T ≤ u`. -/
theorem o11c7_terminal {qq T u S M qb ε B₀ c₃ e : ℝ} {n : ℕ} (hε : 0 < ε) (hc₃ : 0 ≤ c₃)
    (hqn : qq ^ n ≤ c₃ * ε ^ (B₀ + 2)) (hT0 : 0 ≤ T) (hT : T ≤ e * max (M * S) 0)
    (hS : 0 ≤ S) (hsmall : c₃ * ε ^ (2 : ℝ) * (e * M) ≤ 1 / 2) (hqb : ε ^ B₀ / 2 ≤ qb)
    (hu : qb * S ≤ u) : qq ^ n * T ≤ u := by
  have hεB : 0 < ε ^ B₀ := Real.rpow_pos_of_pos hε _
  have hsplit : ε ^ (B₀ + 2) = ε ^ B₀ * ε ^ (2 : ℝ) := Real.rpow_add hε _ _
  have hu0 : 0 ≤ u := le_trans (mul_nonneg (le_trans (by positivity) hqb) hS) hu
  have hqn0 : 0 ≤ qq ^ n ∨ qq ^ n < 0 := le_or_gt 0 (qq ^ n)
  rcases le_or_gt 0 M with hM | hM
  · have hmax : max (M * S) 0 = M * S := max_eq_left (mul_nonneg hM hS)
    rw [hmax] at hT
    have hc0 : 0 ≤ c₃ * ε ^ (B₀ + 2) := mul_nonneg hc₃ (Real.rpow_nonneg hε.le _)
    rcases hqn0 with hqn0 | hqn0
    · calc qq ^ n * T ≤ (c₃ * ε ^ (B₀ + 2)) * (e * (M * S)) :=
            mul_le_mul hqn hT hT0 hc0
        _ = ε ^ B₀ * (c₃ * ε ^ (2 : ℝ) * (e * M)) * S := by rw [hsplit]; ring
        _ ≤ ε ^ B₀ * (1 / 2) * S :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hεB.le) hS
        _ = ε ^ B₀ / 2 * S := by ring
        _ ≤ qb * S := mul_le_mul_of_nonneg_right hqb hS
        _ ≤ u := hu
    · nlinarith
  · have hmax : max (M * S) 0 = 0 := max_eq_right (by nlinarith)
    rw [hmax, mul_zero] at hT
    have : T = 0 := le_antisymm hT hT0
    rw [this, mul_zero]; exact hu0

/-! ## §3. The span at one realization (the O8 engine on the discounted common path) -/

/-- **The discounted span at one label** (deterministic; §L2's mechanism): at a good field, for a
chain centre `z` and a label level `j` strictly below the window level `j₀ = t18MesoLevel R N`, with
the chain environment at `z`, the window box inside `K_{0,R}`, both menu points outside the window,
and the output profile `F` vanishing on every chain annulus (`c7_untouched`), any two visits of
`closure W ⊆ closure (s18CBall z (4·64^{j+1}))` by the unit-speed geodesic of the discounted field
`ω − F` are at most `AHc·u(64^{j+1}) + q^n·D_{ω−F}[K](x, y)` apart, `q = εc/(1+εc)`,
`n = (j₀ − (j+1)).toNat`. The engine is `t18sa_commonUnitPath_coreSpan_ann` (L3b's packaging of
O8's `t18o8_discountedGeodesic_coreSpan_ann` on the common unit path; same nested recurrence
`t18sa_core_nested_ann`) on the chain `ρ_k = 4·64^{j₀−k}`, exactly as `c7r_spanC7R_holds`. -/
theorem o11c7_span_at (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun ω (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r) (εc AHc : ℝ) (hεc : 0 < εc) (hAHc : 0 ≤ AHc)
    (N : ℕ) (z : Space p.d) (j : ℤ) (hj : j + 1 < t18MesoLevel R N)
    (henv : t18ChainEnv p D c εc AHc R ω z (t18MesoLevel R N) (j + 1))
    (hbox : ∀ w : Space p.d, cubicalRadius (w - z) ≤ t18MesoRadius R N →
      w ∈ cappedConstraint (0 : Space p.d) R)
    (hx : t18MesoRadius R N ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : t18MesoRadius R N ≤ cubicalRadius ((y : Space p.d) - z))
    (hF0 : ∀ l : ℤ, j + 1 ≤ l → l < t18MesoLevel R N →
      ∀ w ∈ S15.annulusBox z (4 * (64 : ℝ) ^ l) (4 * (64 : ℝ) ^ (l + 1)), F w = 0)
    (W : Set (Space p.d)) (hW : W ⊆ s18CBall z (4 * (64 : ℝ) ^ (j + 1))) :
    ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F))),
    ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F))),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F)) τ₁ ∈
        closure W →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F)) τ₂ ∈
        closure W →
      τ₂ - τ₁ ≤ AHc * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω +
        (εc / (1 + εc)) ^ (t18MesoLevel R N - (j + 1)).toNat *
          s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-F)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ h1 h2
  set j₀ : ℤ := t18MesoLevel R N with hj₀
  set n : ℕ := (j₀ - (j + 1)).toNat with hn
  set A := (D ω).toExtMetric with hA
  set qq : ℝ := εc / (1 + εc) with hqq
  set ρk : ℕ → ℝ := fun k => 4 * (64 : ℝ) ^ (j₀ - (k : ℤ)) with hρdef
  have hρpos : ∀ k, 0 < ρk k := fun k => by simp only [hρdef]; positivity
  have hρs : ∀ k : ℕ, ρk (k + 1) = 4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1) := fun k => by
    simp only [hρdef]; push_cast; rw [sub_sub]
  have hρmono : ∀ k : ℕ, ρk k ≤ ρk 0 := fun k => by
    simp only [hρdef]
    gcongr
    · norm_num
    · omega
  have hρ0 : ρk 0 = t18MesoRadius R N := by simp [hρdef, t18MesoRadius, hj₀]
  have hnZ : ((n : ℕ) : ℤ) = j₀ - (j + 1) := Int.toNat_of_nonneg (by omega)
  have hρn : ρk n = 4 * (64 : ℝ) ^ (j + 1) := by
    simp only [hρdef]; congr 2; rw [hnZ]; ring
  set sU : ℕ → ℝ := fun k => i11RawUnit p c ((64 : ℝ) ^ (j₀ - (k : ℤ) - 1)) z ω with hsUdef
  have hsU : ∀ k, 0 < sU k := fun k => by
    simp only [hsUdef, i11RawUnit]; exact mul_pos (hc _ (by positivity)) (Real.exp_pos _)
  set X : ℕ → ℝ≥0∞ := fun k => S15.localCoreExcess
      (S15.localRho A (S15.annulusBox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1))
        (4 * (64 : ℝ) ^ (j₀ - (k : ℤ)))))
      (S15.annulusBox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1)) (4 * (64 : ℝ) ^ (j₀ - (k : ℤ))) ∩
        (cappedConstraint (0 : Space p.d) R))
      (HigherDimLFPP.DGZ.cbox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1)))
      (HigherDimLFPP.DGZ.obox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ)))) εc (sU k) with hXdef
  set a : ℕ → ℝ := fun k => qq ^ (n - 1 - k) * sU k with hadef
  have ha : ∀ k, 0 < a k := fun k => by
    simp only [hadef]; exact mul_pos (pow_pos (div_pos hεc (by linarith)) _) (hsU k)
  set u : ℝ := i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω with hudef
  have hu0 : 0 ≤ u := by
    simp only [hudef, i11RawUnit]; exact (mul_pos (hc _ (by positivity)) (Real.exp_pos _)).le
  have henv' : ∑ k ∈ Finset.range n, ENNReal.ofReal (a k) * X k ≤ ENNReal.ofReal (AHc * u) :=
    henv
  have hXfin : ∀ k ∈ Finset.range n, X k ≠ ⊤ := by
    intro k hk htop
    have h1 : ENNReal.ofReal (a k) * X k ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (a k) * X k :=
      Finset.single_le_sum (f := fun k => ENNReal.ofReal (a k) * X k) (fun _ _ => zero_le) hk
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (ha k)).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (h1.trans henv'))
  set Y : ℕ → ℝ := fun k => (X k).toReal with hYdef
  set U : ℕ → Set (Space p.d) := fun k => S15.annulusBox z (ρk (k + 1)) (ρk k) with hUdef
  have hcore : ∀ k < n, S15.localCoreExcess (S15.localRho A (U k))
      (S15.annulusBox z (ρk (k + 1)) (ρk k) ∩ (cappedConstraint (0 : Space p.d) R))
      (HigherDimLFPP.DGZ.cbox z (ρk (k + 1)))
      (HigherDimLFPP.DGZ.obox z (ρk k)) εc (sU k) ≤ ENNReal.ofReal (Y k) := by
    intro k hk
    simp only [hYdef, hUdef]
    rw [ENNReal.ofReal_toReal (hXfin k (Finset.mem_range.mpr hk)), hρs k]
  have hUK : ∀ k < n, U k ⊆ (cappedConstraint (0 : Space p.d) R) := by
    intro k _ w hw
    apply hbox
    have hmem : w ∈ HigherDimLFPP.DGZ.cbox z (ρk k) := hw.1
    exact (t18o17_rad_le_of_mem_cbox (hρpos k).le hmem).trans (hρ0 ▸ hρmono k)
  have hF0' : ∀ k < n, ∀ v ∈ U k, F v = 0 := by
    intro k hk v hv
    have hv' : v ∈ S15.annulusBox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1))
        (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1 + 1)) := by
      have : j₀ - (k : ℤ) - 1 + 1 = j₀ - (k : ℤ) := by ring
      rw [this, ← hρs k]; exact hv
    exact hF0 (j₀ - (k : ℤ) - 1) (by omega) (by omega) v hv'
  have hρdec : ∀ k < n, ρk (k + 1) ≤ ρk k := fun k _ => by
    simp only [hρdef]
    gcongr
    · norm_num
    · omega
  have hY0 : ∀ k < n, 0 ≤ Y k := fun k _ => ENNReal.toReal_nonneg
  have hKU : ∀ k < n, S15.annulusBox z (ρk (k + 1)) (ρk k) ∩
      (cappedConstraint (0 : Space p.d) R) ⊆ U k := fun k _ => inter_subset_left
  have hWn : W ⊆ s18CBall z (ρk n) := by rw [hρn]; exact hW
  have hx0 : ρk 0 ≤ cubicalRadius ((x : Space p.d) - z) := by rw [hρ0]; exact hx
  have hy0 : ρk 0 ≤ cubicalRadius ((y : Space p.d) - z) := by rw [hρ0]; exact hy
  have heng := t18sa_commonUnitPath_coreSpan_ann p D Sel x y hxy hSelRel ω hg F hfin z W U ρk
    hεc.le sU Y n hUK hF0' hρdec (hρpos n) (fun k _ => hsU k) hY0 hKU hcore hWn hx0 hy0
    τ₁ hτ₁ τ₂ hτ₂ h1 h2
  have hsum : ∑ k ∈ Finset.range n, qq ^ (n - 1 - k) * (sU k * Y k) ≤ AHc * u := by
    have hnn : ∀ k ∈ Finset.range n, 0 ≤ a k * Y k := fun k _ =>
      mul_nonneg (ha k).le ENNReal.toReal_nonneg
    have heq : ∑ k ∈ Finset.range n, qq ^ (n - 1 - k) * (sU k * Y k) =
        ∑ k ∈ Finset.range n, a k * Y k :=
      Finset.sum_congr rfl fun k _ => by simp only [hadef]; ring
    rw [heq]
    have h1 : ENNReal.ofReal (∑ k ∈ Finset.range n, a k * Y k) ≤ ENNReal.ofReal (AHc * u) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) henv'
      rw [ENNReal.ofReal_mul (ha k).le, hYdef, ENNReal.ofReal_toReal (hXfin k hk)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hAHc hu0)).mp h1
  linarith

/-! ## §4. Crossing times along the discounted path; non-interleaving -/

/-- **The discounted common unit path's facts** (deterministic; as inside
`t18sa_commonUnitPath_coreSpan_ann`): continuous on `[0, L]`, distances at most elapsed times, and
endpoints `x`, `y`. -/
theorem o11c7_unitPath_facts (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤) :
    ContinuousOn (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)))
        (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)))) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b →
        b ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) →
        (D (addFun h (-F))).toExtMetric
          (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) a,
           s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) b) ≤
          ENNReal.ofReal (b - a)) ∧
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) 0 = x ∧
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))
        (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))) = y := by
  set g := addFun h (-F) with hgdef
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel h hg F hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F h) with hγ
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y g
    with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / (L' : ℝ)) := fun τ => by
    simp only [hPdef, s18CommonUnitPath, hLL', hγ, s18BasePath, hgdef]
  obtain ⟨hP, -, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D g).toExtMetric x y γ hγc hγK hγ0 hγ1 rfl hL'pos hspeed hIL P hPγ
  have hPc : ContinuousOn P (Icc 0 (L' : ℝ)) := by
    rw [show P = fun τ => γ (τ / (L' : ℝ)) from funext hPγ]
    exact ((ContinuousMap.IccExtendCM (s18BasePath Sel F h)).continuous.comp
      (continuous_id.div_const _)).continuousOn
  rw [hLL']
  refine ⟨hPc, fun a b ha hab hb => ?_, hP0, hPL⟩
  calc (D g).toExtMetric (P a, P b) ≤ (D g).toExtMetric.len P a b :=
        (D g).toExtMetric.le_len P hab
    _ = ENNReal.ofReal (b - a) := S15.len_eq_of_hasUnitSpeedOn hunit ha hab hb

/-- **A crossing of an untouched shell costs its charge in time** (deterministic): along a path with
`A(P a, P b) ≤ b − a`, going from `ρ ≤ s` to `ρ ≥ 2s` (or back) across a shell with lower crossing
`m` takes time at least `m`. -/
theorem o11c7_cross_time {d : ℕ} (A : ExtMetric (Space d)) (P : ℝ → Space d) {L : ℝ}
    (hPc : ContinuousOn P (Icc 0 L))
    (hdist : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → A (P a, P b) ≤ ENNReal.ofReal (b - a))
    (z : Space d) {s m : ℝ} (hs : 0 < s) (hcross : MiddleShellLowerCrossing A z s m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hin : (cubicalRadius (P a - z) ≤ s ∧ 2 * s ≤ cubicalRadius (P b - z)) ∨
      (2 * s ≤ cubicalRadius (P a - z) ∧ cubicalRadius (P b - z) ≤ s)) :
    m ≤ b - a := by
  set φ : ℝ → ℝ := fun t => cubicalRadius (P t - z) with hφ
  have hφc : ContinuousOn φ (Icc a b) :=
    ((continuous_cubicalRadius.comp (continuous_id.sub continuous_const)).comp_continuousOn
      (hPc.mono (Icc_subset_Icc ha hb)))
  have hsymm : ∀ u v, A (P u, P v) = A (P v, P u) := fun u v => by
    rw [← ExtMetric.edist_pt, ← ExtMetric.edist_pt, edist_comm]
  have key : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ENNReal.ofReal m ≤ A (P t₁, P t₂) →
      m ≤ b - a := by
    intro t₁ t₂ h1 h12 h2 hm
    have h3 := hm.trans (hdist t₁ t₂ (ha.trans h1) h12 (h2.trans hb))
    have h4 : m ≤ t₂ - t₁ := by
      by_contra hcon
      push Not at hcon
      have : ENNReal.ofReal (t₂ - t₁) < ENNReal.ofReal m :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [sub_nonneg.mpr h12])).mpr hcon
      exact absurd h3 (not_le.mpr this)
    linarith
  rcases hin with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨t₂, ht₂, hφ₂⟩ := intermediate_value_Icc hab hφc ⟨by linarith, hB⟩
    have hφc' : ContinuousOn φ (Icc a t₂) := hφc.mono (Icc_subset_Icc le_rfl ht₂.2)
    obtain ⟨t₁, ht₁, hφ₁⟩ := intermediate_value_Icc ht₂.1 hφc' ⟨hA, by
      show s ≤ φ t₂; rw [hφ₂]; linarith⟩
    exact key t₁ t₂ ht₁.1 ht₁.2 ht₂.2 (hcross _ _ hφ₁ hφ₂)
  · obtain ⟨t₂, ht₂, hφ₂⟩ := intermediate_value_Icc' hab hφc ⟨hB, by linarith⟩
    have hφc' : ContinuousOn φ (Icc a t₂) := hφc.mono (Icc_subset_Icc le_rfl ht₂.2)
    obtain ⟨t₁, ht₁, hφ₁⟩ := intermediate_value_Icc' ht₂.1 hφc' ⟨by
      show φ t₂ ≤ 2 * s; rw [hφ₂]; linarith, hA⟩
    refine key t₁ t₂ ht₁.1 ht₁.2 ht₂.2 ?_
    rw [hsymm]
    exact hcross _ _ hφ₂ hφ₁

/-- **Non-interleaving from the span and an untouched escape crossing** (deterministic): if any two
visits of the inner region `ρ ≤ s` are at most `Λ·u` apart, and the shell `[s, 2s]` has lower
crossing `m` with `Λ·u < 2m`, then no visit of the far region `ρ ≥ 2s` lies between two visits of
the inner region. -/
theorem o11c7_nonInterleave {d : ℕ} (A : ExtMetric (Space d)) (P : ℝ → Space d) {L : ℝ}
    (hPc : ContinuousOn P (Icc 0 L))
    (hdist : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → A (P a, P b) ≤ ENNReal.ofReal (b - a))
    (z : Space d) {s m Λu : ℝ} (hs : 0 < s) (hcross : MiddleShellLowerCrossing A z s m)
    (hΛ : Λu < 2 * m)
    {τ₁ τ₂ τ₃ : ℝ} (h₁ : τ₁ ∈ Icc 0 L) (h₃ : τ₃ ∈ Icc 0 L) (h12 : τ₁ ≤ τ₂) (h23 : τ₂ ≤ τ₃)
    (hspan : τ₃ - τ₁ ≤ Λu)
    (hin₁ : cubicalRadius (P τ₁ - z) ≤ s) (hout : 2 * s ≤ cubicalRadius (P τ₂ - z))
    (hin₃ : cubicalRadius (P τ₃ - z) ≤ s) : False := by
  have hτ₂ : τ₂ ∈ Icc 0 L := ⟨h₁.1.trans h12, h23.trans h₃.2⟩
  have hm1 := o11c7_cross_time A P hPc hdist z hs hcross h₁.1 h12 hτ₂.2 (Or.inl ⟨hin₁, hout⟩)
  have hm2 := o11c7_cross_time A P hPc hdist z hs hcross hτ₂.1 h23 h₃.2 (Or.inr ⟨hout, hin₃⟩)
  linarith

/-! ## §5. The span event and event 4 at one realization (allowed subsets, per-centre chain) -/

/-- **The discounted length is at most `e^{ξ fb}` times the menu cap** (deterministic): at a good
field, with `|F| ≤ fb` everywhere, `D_{ω−F}[K](x, y) ≤ e^{ξ fb} D_ω[K](x, y)`
(`s18_baseField_eq_weighted`, `t18o12c7_internal_weighted_le_on`). -/
theorem o11c7_len_le (p : Parameters) (D : Rule p) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (ω : Distribution p.d)
    (hg : ω ∈ s18GoodField p D) (Fz : C(Space p.d, ℝ)) {fb X : ℝ} (hFb : ∀ w, |Fz w| ≤ fb)
    (hcap : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      ENNReal.ofReal X) :
    s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-Fz)) ≤
      Real.exp (p.ξ.1 * fb) * max X 0 := by
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * Fz v) with hwt
  have hwc : Continuous wt := Real.continuous_exp.comp (continuous_const.mul Fz.continuous)
  have hw : Continuous (wt ∘ (D ω).toExtMetric.val) := hwc.comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hwM : ∀ v ∈ cappedConstraint (0 : Space p.d) R, wt v ≤ Real.exp (p.ξ.1 * fb) := by
    intro v _
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (hFb v)).1
    nlinarith
  have h1 : (D (addFun ω (-Fz))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      ENNReal.ofReal (Real.exp (p.ξ.1 * fb)) *
        (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [s18_baseField_eq_weighted p D hg Fz]
    exact t18o12c7_internal_weighted_le_on (D ω).toExtMetric wt hw hpos (Real.exp_pos _) _ hwM
      (x, y)
  unfold s18CommonLength
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
  calc _ ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * fb)) *
        (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := h1
    _ ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * fb)) * ENNReal.ofReal (max X 0) := by
        gcongr
        exact hcap.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * max X 0) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- **O11C7's span event at one realization** (deterministic; allowed subsets; per-centre chain).
At a good field `ω` with the menu cap `D_ω[K](x, y) ≤ Mcap·u_R(0)`, for an allowed subset `Z` of `S0`
at `Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR` and every selected label `i ∈ Z`:
* (D3a) `r_i ≤ εR`, both menu points `> R/16` from `z_i`, `R ≤ ρ(z_i) ≤ 2R`;
* the unit bin `q_b u_R(0) ≤ u_i ≤ 2 q_b u_R(0)`;
* (C, per-centre) `i.2.1 + 1 < t18MesoLevel R (c7Nν ε ν)` and a chain centre `x'` with
  `ρ(z_i − x') ≤ r_i`, the chain environment at `x'` to the mesoscopic top, and the unit comparison
  `u(r_i, x') ≤ Ku·u_i`;
* (E) an escape shell `[s, 2s]`, `4r_i ≤ s`, `2s ≤ t18MesoRadius`, with `D_ω`-crossing `≥ mE·u_i`;
then `ω` lies in the span event of `F_Z` with span constant `Λ' ≥ AHc·Ku + 1`, provided
`AHc·Ku + 1 < 2·mE`, (D), the depth `c7Nν ε ν ≥ 2` and the smallness
`64^{3(B₀+2)/(1−ν)} ε² e^{ξ fb} Mcap ≤ 1/2`. -/
theorem o11c7_spanEvent_at (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ} (hR : 0 < R)
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {Mcap : ℝ}
    (hcap : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      ENNReal.ofReal (Mcap * i11RawUnit p c R 0 ω))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    {fb : ℝ} (hfb : ∀ i w, |f i w| ≤ fb)
    (S0 Z : Finset (T18C4Lab p.d)) (Fz : C(Space p.d, ℝ)) (hF : ∀ w, Fz w = ∑ i ∈ Z, f i w)
    {ε ν B₀ εc AHc Ku mE Λ' qb : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hB₀ : 0 ≤ B₀) (hN2 : 2 ≤ c7Nν ε ν) (hεc : 0 < εc) (hAHc : 0 ≤ AHc)
    (hD : εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))))
    (hsmall : (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (2 : ℝ) *
      (Real.exp (p.ξ.1 * fb) * Mcap) ≤ 1 / 2)
    (hqb : ε ^ B₀ / 2 ≤ qb) (hΛ : AHc * Ku + 1 ≤ Λ') (hmE : AHc * Ku + 1 < 2 * mE)
    (W : T18C4Lab p.d → Set (Space p.d))
    (hWin : ∀ i ∈ S0, W i ⊆ {w | cubicalRadius (w - i.1) < 2 * t18c4radR i})
    (hZ : S18AllowedSubset S0
      (s18Forbidden S0 t18c4zR (2 * t18MesoRadius R (c7Nν ε ν) + ε * R)) Z)
    (hlab : ∀ i ∈ S0, t18c4radR i ≤ ε * R ∧ R / 16 < cubicalRadius ((x : Space p.d) - i.1) ∧
      R / 16 < cubicalRadius ((y : Space p.d) - i.1) ∧ R ≤ cubicalRadius i.1 ∧
      cubicalRadius i.1 ≤ 2 * R)
    (hunit : ∀ i ∈ S0, qb * i11RawUnit p c R 0 ω ≤ i11RawUnit p c (t18c4radR i) i.1 ω ∧
      i11RawUnit p c (t18c4radR i) i.1 ω ≤ 2 * qb * i11RawUnit p c R 0 ω)
    (hC : ∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R (c7Nν ε ν) ∧
      ∃ x' : Space p.d, cubicalRadius (i.1 - x') ≤ t18c4radR i ∧
        t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ∧
        i11RawUnit p c (t18c4radR i) x' ω ≤ Ku * i11RawUnit p c (t18c4radR i) i.1 ω)
    (hE : ∀ i ∈ S0, ∃ s : ℝ, 4 * t18c4radR i ≤ s ∧ 2 * s ≤ t18MesoRadius R (c7Nν ε ν) ∧
      MiddleShellLowerCrossing (D ω).toExtMetric i.1 s
        (mE * i11RawUnit p c (t18c4radR i) i.1 ω)) :
    ω ∈ i11SpanEvent p D Sel Z Fz (cappedConstraint (0 : Space p.d) R) x y c R t18c4zR t18c4radR
      Λ' qb W := by
  set N : ℕ := c7Nν ε ν with hNdef
  set meso : ℝ := t18MesoRadius R N with hmesodef
  have hmeso : meso ≤ R / 1024 := o11c7_mesoRadius_le2 hR hN2
  have hmeso0 : 0 < meso := by simp only [hmesodef, t18MesoRadius]; positivity
  have hεR : 0 ≤ ε * R := by positivity
  have hsepZ := o11c7_sep_of_allowed hZ
  have hlevZ : ∀ a ∈ Z, a.2.1 + 1 < t18MesoLevel R N := fun a ha => (hC a (hZ.1 ha)).1
  have hfinω : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ :=
    lt_of_le_of_lt hcap ENNReal.ofReal_lt_top
  have hfin := t18o12c7_fin_discounted p D x y ω hg Fz hfinω
  obtain ⟨hPc, hdist, -, -⟩ := o11c7_unitPath_facts p D Sel x y hxy hSelRel ω hg Fz hfin
  set L := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-Fz)) with hLdef
  set P := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun ω (-Fz))
    with hPdef
  have hS0 : 0 < i11RawUnit p c R 0 ω := mul_pos (hc R hR) (Real.exp_pos _)
  simp only [i11SpanEvent, mem_setOf_eq]
  intro i hi
  have hiS := hZ.1 hi
  obtain ⟨hlev, x', hx'i, henv, hKu'⟩ := hC i hiS
  obtain ⟨hrε, hxR, hyR, hz1, hz2⟩ := hlab i hiS
  have hr0 : 0 < t18c4radR i := t18c4radR_pos i
  have hu0 : 0 < i11RawUnit p c (t18c4radR i) i.1 ω := mul_pos (hc _ hr0) (Real.exp_pos _)
  have h256 : 256 * t18c4radR i ≤ meso := o11c7_rad_le_meso hlev
  have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
  -- |F_Z| ≤ fb
  have hfb0 : 0 ≤ fb := (abs_nonneg _).trans (hfb i 0)
  have hFb : ∀ w, |Fz w| ≤ fb := fun w => by
    rw [hF]; exact o11c7_profileSum_abs_le f hsuppA hfb hfb0 Z hεR hlevZ hsepZ w
  -- the chain at `x'`
  have hF0 := c7_untouched_at f hsuppA S0 Z Fz hF hεR (fun a ha => (hC a ha).1) hZ i hi x' hx'i
  have hWx' : W i ⊆ s18CBall x' (4 * (64 : ℝ) ^ (i.2.1 + 1)) := by
    intro w hw
    have h1 := hWin i hiS hw
    simp only [mem_setOf_eq] at h1
    have h2 := cubicalRadius_sub_le w i.1 x'
    show cubicalRadius (w - x') ≤ 4 * (64 : ℝ) ^ (i.2.1 + 1)
    linarith
  have hbox : ∀ w : Space p.d, cubicalRadius (w - x') ≤ t18MesoRadius R N →
      w ∈ cappedConstraint (0 : Space p.d) R := by
    intro w hw
    have h1 := cubicalRadius_sub_le w x' i.1
    rw [cubicalRadius_sub_comm x' i.1] at h1
    refine t18o17_box_sub_capped_of_label (r := meso / 2) hz1 hz2 (by linarith) w ?_
    linarith
  have hx' : t18MesoRadius R N ≤ cubicalRadius ((x : Space p.d) - x') := by
    have h1 := cubicalRadius_sub_le (x : Space p.d) x' i.1
    rw [cubicalRadius_sub_comm x' i.1] at h1
    linarith
  have hy' : t18MesoRadius R N ≤ cubicalRadius ((y : Space p.d) - x') := by
    have h1 := cubicalRadius_sub_le (y : Space p.d) x' i.1
    rw [cubicalRadius_sub_comm x' i.1] at h1
    linarith
  have hspan0 := o11c7_span_at p D Sel x y hxy hSelRel ω hg Fz hfin c hc εc AHc hεc hAHc N x'
    i.2.1 hlev henv hbox hx' hy' hF0 (W i) hWx'
  -- the terminal term
  have hq0 : 0 ≤ εc / (1 + εc) := div_nonneg hεc.le (by linarith)
  have hdepth := o11c7_depth_ge hε hε1 hν0.le hR (j := i.2.1) hrε
  have hpow := o11c7_pow_le hε hν1 hB₀ hq0 hD hdepth
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLlen : L ≤ Real.exp (p.ξ.1 * fb) * max (Mcap * i11RawUnit p c R 0 ω) 0 :=
    o11c7_len_le p D x y ω hg Fz hFb hcap
  have hterm := o11c7_terminal hε (by positivity) hpow hL0 hLlen hS0.le hsmall hqb (hunit i hiS).1
  have htot : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, P τ₁ ∈ closure (W i) → P τ₂ ∈ closure (W i) →
      τ₂ - τ₁ ≤ (AHc * Ku + 1) * i11RawUnit p c (t18c4radR i) i.1 ω := by
    intro τ₁ h1 τ₂ h2 hv1 hv2
    have hb := hspan0 τ₁ h1 τ₂ h2 hv1 hv2
    have hAK : AHc * i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) x' ω ≤
        AHc * (Ku * i11RawUnit p c (t18c4radR i) i.1 ω) :=
      mul_le_mul_of_nonneg_left hKu' hAHc
    have : (AHc * Ku + 1) * i11RawUnit p c (t18c4radR i) i.1 ω =
        AHc * (Ku * i11RawUnit p c (t18c4radR i) i.1 ω) + i11RawUnit p c (t18c4radR i) i.1 ω := by
      ring
    rw [this]
    linarith
  refine ⟨?_, ?_, (hunit i hiS).2⟩
  · intro τ₁ h1 τ₂ h2 _ hv1 hv2
    exact (htot τ₁ h1 τ₂ h2 hv1 hv2).trans (mul_le_mul_of_nonneg_right hΛ hu0.le)
  · intro i' hi' hne τ₁ τ₂ τ₃ h1 h3 h12 h23 hv1 hv2 hv3
    obtain ⟨s, hs1, hs2, hcross⟩ := hE i hiS
    have hs0 : 0 < s := by linarith
    have hvan : ∀ w, s ≤ cubicalRadius (w - i.1) → cubicalRadius (w - i.1) ≤ 2 * s → Fz w = 0 :=
      fun w hw1 hw2 => o11c7_untouched_range f hsuppA Z Fz hF hεR hlevZ hsepZ i hi w
        (by linarith) (by linarith)
    have hcross' := s18_middleShellLowerCrossing_shift p D hg Fz hs0 hvan hcross
    have hin : ∀ τ, P τ ∈ closure (W i) → cubicalRadius (P τ - i.1) ≤ s := by
      intro τ hv
      have := o11c7_closure_sub (hWin i hiS) hv
      simp only [mem_setOf_eq] at this
      linarith
    have hout : 2 * s ≤ cubicalRadius (P τ₂ - i.1) := by
      have hi'S := hZ.1 hi'
      have h1' := o11c7_closure_sub (hWin i' hi'S) hv2
      simp only [mem_setOf_eq] at h1'
      have hm' := o11c7_rad_le_meso (hlevZ i' hi')
      have hrr' : t18c4radR i' = (64 : ℝ) ^ (i'.2.1 + 1) := rfl
      have hs := hsepZ i hi i' hi' hne
      have h4 := cubicalRadius_sub_le i.1 (P τ₂) i'.1
      rw [cubicalRadius_sub_comm i.1 (P τ₂)] at h4
      linarith
    exact o11c7_nonInterleave _ P hPc hdist i.1 hs0 hcross'
      (Λu := (AHc * Ku + 1) * i11RawUnit p c (t18c4radR i) i.1 ω) (by nlinarith) h1 h3 h12 h23
      (htot τ₁ h1 τ₃ h3 hv1 hv3) (hin _ hv1) hout (hin _ hv3)

/-! ## §6. The C7 builder premise and O11C7 at the gate -/

/-- **(E) The untouched escape shell at every label of `S0`**: some middle shell `[s, 2s]` with
`4r_i ≤ s` and `2s ≤ t18MesoRadius R (c7Nν ε ν)` has `D_ω`-lower crossing `≥ mE·u(r_i, z_i)`. -/
def c7EscapeShell (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν mE ε R : ℝ) (ω : Distribution p.d)
    (S0 : Finset (T18C4Lab p.d)) : Prop :=
  ∀ i ∈ S0, ∃ s : ℝ, 4 * t18c4radR i ≤ s ∧ 2 * s ≤ t18MesoRadius R (c7Nν ε ν) ∧
    MiddleShellLowerCrossing (D ω).toExtMetric i.1 s (mE * i11RawUnit p c (t18c4radR i) i.1 ω)

/-- **The C7 builder premise on a label set** (QAUDIT-9 §K5 item 5, §L2, ruling Q67): the gate
builder's premises `T18CoreBuilderPremG` with C7's working predicate `t18WorkC7`, **without** the
gate's per-`S0` mesoscopic separation (AUD-KS-2 F1: (S) is EXCESS and makes the builder vacuous;
the separation lives in the allowed subsets, `Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR`), with
* (C, per-centre; ruling Q67 (i)) the label strictly below the mesoscopic top, and a fixed chain centre
  `x'` within `r_i` of the label centre carrying the chain environment to the top
  `t18MesoLevel R (c7Nν ε ν)`, with the dense unit comparison `u(r_i, x') ≤ Ku·u(r_i, z_i)`
  (AUD-KS-2 §3.4; at `x' = z_i`, `Ku = 1` this is §L2's own-centre (C));
* (E) an untouched escape shell: some `s ∈ [4r_i, t18MesoRadius/2]` whose middle shell `[s, 2s]` has
  `D_ω`-lower crossing `≥ mE·u(r_i, z_i)` (the non-interleaving input; see the report, finding N1).
`O17`'s occupation clause (`c7OccEvent`) is not included: O11C7 does not read it, and any stronger
premise is accepted through `T18SurvivorSpanEventC7A.mono`. -/
def T18CoreBuilderPremC7b (p : Parameters) (D E : Rule p) (ω : Distribution p.d) (R : ℝ) (k : ℕ)
    (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (εc AHc Ku ν mE : ℝ) (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ)
    (N n : ℕ) (P : ℝ → Space p.d) (L u v : ℝ) {nc J : ℕ} (b : ℕ × Fin nc × Fin J × ℕ)
    (S0 gridb : Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  S0 ⊆ gridb ∧
  v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
  2 * k ≤ S0.card ∧
  2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
    S0.card ∧
  ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
  a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc ∧
  (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
    T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
      aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) ∧
  (∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1) ∧
  (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
    wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) ∧
  (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
    i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) ∧
  -- (C), per-centre (ruling Q67 (i))
  (∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R (c7Nν ε ν) ∧
    ∃ x' : Space p.d, cubicalRadius (i.1 - x') ≤ t18c4radR i ∧
      t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ∧
      i11RawUnit p c (t18c4radR i) x' ω ≤ Ku * i11RawUnit p c (t18c4radR i) i.1 ω) ∧
  -- (E), the escape shell
  c7EscapeShell p D c ν mE ε R ω S0

/-- The C7 builder premise as read at one antecedent of `hlabCR` (O12C7's `T18C7PremT`), with the
gate's instantiation (`AH := AUp`, `r₀ := r₁R`, `N n` at `ε`, the base common path, `Ccmp := C`,
`Lc :=` the base length). -/
def t18PremC7b (p : Parameters) (D E : Rule p) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ)
    (K : T18C7Consts) (εc AHc Ku ν mE : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (G : Set ℤ) (AUp Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (v₀ wm a : ℝ) :
    T18C7PremT p M J :=
  fun Sel ε R hR e ω u v b S0 =>
    T18CoreBuilderPremC7b p D E ω R k c Θ aH aO K εc AHc Ku ν mE (Work ω) G AUp ε Cw bw (r₁ * R)
      (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)

/-- **The survivor's span event at C7 on allowed subsets** (`T18SurvivorSpanEventC7` with the
conclusion for the allowed subsets `Z` at `Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR` only — the
k-subsets the paper separates, 4423–4426; ruling Q67 (ii)). -/
def T18SurvivorSpanEventC7A (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (ν : ℝ) (Prem : T18C7PremT p M J) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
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
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    Prem Sel ε R hR e ω u v b S0 →
    ∀ Z, S18AllowedSubset S0
      (s18Forbidden S0 t18c4zR (2 * t18MesoRadius R (c7Nν ε ν) + ε * R)) Z →
    ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
      (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R
      t18c4zR t18c4radR K.Λ' (assemblyQ b) (fun i => (t18c4Θ Θ i).base.W)

/-- The allowed-subset span event is monotone in the premise. -/
theorem T18SurvivorSpanEventC7A.mono {p : Parameters} {D E : Rule p} [DecidableEq (T18C4Lab p.d)]
    {c : ℝ → ℝ} {AUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d}
    {hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R}
    {hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {C B₀ : ℝ} {M : ℕ} [NeZero M] {J : ℕ} {θ₀ : ℝ}
    {F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)}
    {σ : ℤ} {θ εMax₀ : ℝ} {Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d}
    {Work : Distribution p.d → Space p.d → ℤ → Prop} {G : Set ℤ} {Lcap ρ : ℝ}
    {Ex : ℝ → ℝ → Set (Distribution p.d)} {K : T18C7Consts} {ν : ℝ} {Prem Prem' : T18C7PremT p M J}
    (hPP : ∀ Sel ε R hR e ω u v b S0, Prem' Sel ε R hR e ω u v b S0 → Prem Sel ε R hR e ω u v b S0)
    (h : T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ
      εMax₀ Θ Work G Lcap ρ Ex K ν Prem) :
    T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ
      εMax₀ Θ Work G Lcap ρ Ex K ν Prem' :=
  fun Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0
    hprem => h Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb
      S0 (hPP _ _ _ _ _ _ _ _ _ _ hprem)

/-- **O11C7** (QAUDIT-9 §K5 item 5, §K′3 item 7, §L2, rulings Q65 and Q67). Binder order: the chain
constants `εc AHc` and the unit-comparison constant `Ku` first, then `∃ Λspan > 0` (`:= AHc·Ku + 1`,
`fb`-free and `K`-free by order), then everything else, with `Λspan ≤ K.Λ'`. Premises: (D) `hD`; the
record's support `hsuppA`, bound `hfb` and sum `hF` for the profiles; the C7 contract `hctr` (window
`W ⊆ {ρ < 2r}`); the escape constant `Λspan < 2·mE`; and the smallness of `εMax₀`
(`ε < 1`, depth `c7Nν ε ν ≥ 2`, `64^{3(B₀+2)/(1−ν)} ε² e^{ξ fb}(AUp + 2η_ε) ≤ 1/2`). Conclusion: the
survivor's span event on allowed subsets, for the C7 builder premise `t18PremC7b`. -/
def T18F4O11C7b (p : Parameters) : Prop :=
  ∀ εc AHc Ku : ℝ, 0 < εc → 0 ≤ AHc → 0 ≤ Ku → ∃ Λspan : ℝ, 0 < Λspan ∧
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (_hc : ∀ r, 0 < r → 0 < c r)
    (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (ν mE : ℝ)
    (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a fb : ℝ)
    (_hν : 0 < ν ∧ ν < 1) (_hB₀ : 0 ≤ B₀)
    (_hD : εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))))
    (_hΛ : Λspan ≤ K.Λ') (_hmE : Λspan < 2 * mE)
    (_hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1)
    (_hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (_hfb : ∀ i w, |f i w| ≤ fb)
    (_hF : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w)
    (_hsmall : ∀ ε ∈ Ioo 0 εMax₀, ε < 1 ∧ 2 ≤ c7Nν ε ν ∧
      (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (2 : ℝ) *
        (Real.exp (p.ξ.1 * fb) * (AUp + 2 * s18RecEta B₀ C ε)) ≤ 1 / 2),
    T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ εMax₀
      Θ Work G Lcap ρ Ex K ν
      (t18PremC7b p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc Ku ν mE Work G AUp Cw bw
        r₁ n N profL v₀ wm a)

/-- **The antecedent facts at one realization** (shared by O11C7's two gate theorems): from the
selector, the good set, the menu cap and `0 ≤ u < v ≤ L`: `x ≠ y`, the selector relation, the
good field, and the base common path's endpoints. -/
theorem o11c7_base_endpoints (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤) :
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω 0 = x ∧
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω
        (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) = y := by
  have hfin0 : (D (addFun ω (-(0 : C(Space p.d, ℝ))))).toExtMetric.internal
      (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
    rw [neg_zero, addFun_zero]; exact hfin
  obtain ⟨-, -, hP0, hPL⟩ := o11c7_unitPath_facts p D Sel x y hxy hSelRel ω hg 0 hfin0
  rw [neg_zero, addFun_zero] at hP0 hPL
  exact ⟨hP0, hPL⟩

/-- **O11C7 is proved** (given its premises; the escape shell (E) is a builder premise, produced by the
named open obligation `T18F4EscC7`). At each antecedent and allowed `Z`: the realization facts as in
`t18F4_o12C7`; from the premise, D3a's label (`r_i ≤ εR` from `i.2.1 + 1 ∈ scaleWin`, the base path's
endpoints `R/16`-far), the unit bin, (C) and (E); the window from the contract (`K.ρc = 2`); then
`o11c7_spanEvent_at` with `Λspan = AHc·Ku + 1`, `Mcap = AUp + 2η_ε` and `t18pdc3c_assemblyQ_ge`. -/
theorem t18F4_o11C7b (p : Parameters) : T18F4O11C7b p := by
  intro εc AHc Ku hεc hAHc hKu
  refine ⟨AHc * Ku + 1, by positivity, ?_⟩
  intro D E _ c hc AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f F σ k θ v₀ εMax₀ Θ
    Work G Lcap ρ Ex aH aO K ν mE Cw bw r₁ n N profL wm a fb hν hB₀ hD hΛ hmE hctr hsuppA hfb hF
    hsmall Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0
    hprem Z hZ
  obtain ⟨hε1, hN2, hsm⟩ := hsmall ε hε
  set x : cappedConstraint (0 : Space p.d) R := ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ with hxdef
  set y : cappedConstraint (0 : Space p.d) R := ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ with hydef
  have hxy : (x : Space p.d) ≠ y := t18o12_ne_of_length_pos p D _ _ ω hu huv hvL
  have hSelRel := hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2)
  have hg : ω ∈ s18GoodField p D := hgood.1.1
  have hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ :=
    lt_of_le_of_lt hint ENNReal.ofReal_lt_top
  obtain ⟨hP0, hPL⟩ := o11c7_base_endpoints p D (Sel R e) x y hxy hSelRel ω hg hfin
  obtain ⟨-, -, -, -, -, -, hD3a, -, -, -, -, hunit, hC, hE⟩ := hprem
  have hρc : K.ρc = 2 := K.h_band.2.1
  refine o11c7_spanEvent_at p D (Sel R e) hR x y hxy hSelRel ω hg c hc hint f hsuppA hfb S0 Z
    (F ε R e b Z.card Z) (hF ε R e b Z.card Z) hε.1 hε1 hν.1 hν.2 hB₀ hN2 hεc hAHc hD hsm
    (t18pdc3c_assemblyQ_ge hB₀ hε.1 hε1 hb) hΛ hmE _ ?_ hZ ?_ hunit hC hE
  · intro i _ w hw
    have h1 := (hctr i.1 (i.2.1 + 1) i.2.2).hWin hw
    rw [hρc] at h1
    exact h1
  · intro i hi
    obtain ⟨t, -, hlab⟩ := hD3a i hi
    obtain ⟨⟨-, hj1, -⟩, -, -, -, hx16, hy16, hz1, hz2, -⟩ := hlab
    rw [hP0] at hx16
    rw [hPL] at hy16
    exact ⟨hj1.2, hx16, hy16, hz1, hz2⟩

/-! ## §7. Event 4 at C7 -/

/-- **Event 4 at one realization** (deterministic): with the span event (`o11c7_spanEvent_at`),
event 2 (given), the menu cap (passed through), the outer crossing from C7's Work (`t18WorkC7`'s third
conjunct, shifted by L1 on the untouched shell `[4r, 8r]`: `c7r_event3_of_work`) and the certificates,
an allowed output lies in event 4 at C7. -/
theorem o11c7_event4_at (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (ω : Distribution p.d)
    (hg : ω ∈ s18GoodField p D) (c : ℝ → ℝ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (U : T18C4Lab p.d → Set (Space p.d)) (S0 Z : Finset (T18C4Lab p.d)) (Fz : C(Space p.d, ℝ))
    (hF : ∀ w, Fz w = ∑ i ∈ Z, f i w) {ε θ' b' c1 C' δ AUpη aD aO aH qb Λ' : ℝ} {n' N : ℕ}
    {K : T18C7Consts} {Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d}
    {Cert : T18C4Lab p.d → Set (Distribution p.d)} {W : T18C4Lab p.d → Set (Space p.d)}
    (hεR : 0 ≤ ε * R)
    (hZ : S18AllowedSubset S0 (s18Forbidden S0 t18c4zR (2 * t18MesoRadius R N + ε * R)) Z)
    (hlev : ∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R N)
    (haD0 : 0 ≤ aD) (haDO : aD ≤ aO) (hqb : 0 ≤ qb) (hS : 0 ≤ i11RawUnit p c R 0 ω)
    (hunit : ∀ i ∈ S0, qb * i11RawUnit p c R 0 ω ≤ i11RawUnit p c (t18c4radR i) i.1 ω)
    (hWork : ∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1)
    (hCert : ∀ i ∈ S0, ω ∈ Cert i)
    (h2 : ω ∈ i11FullOutputEvent2 p D E Sel f U Z Fz (cappedConstraint (0 : Space p.d) R) x y c R
      θ' b' c1 n' C' δ)
    (hcap : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      ENNReal.ofReal (AUpη * i11RawUnit p c R 0 ω))
    (hspan : ω ∈ i11SpanEvent p D Sel Z Fz (cappedConstraint (0 : Space p.d) R) x y c R t18c4zR
      t18c4radR Λ' qb W) :
    ω ∈ i11FullOutputEvent7 p D E Sel f U Z Fz (cappedConstraint (0 : Space p.d) R) x y c R θ' b'
      c1 n' C' δ AUpη t18c4zR t18c4radR (fun i => 4 * t18c4radR i) aD qb Cert Λ' W := by
  have hsepZ := o11c7_sep_of_allowed hZ
  have hlevZ : ∀ a ∈ Z, a.2.1 + 1 < t18MesoLevel R N := fun a ha => hlev a (hZ.1 ha)
  have hcross : ∀ i ∈ Z, MiddleShellLowerCrossing (D (addFun ω (-Fz))).toExtMetric (t18c4zR i)
      (4 * t18c4radR i) (aD * qb * i11RawUnit p c R 0 ω) := by
    intro i hi
    have hiS := hZ.1 hi
    have hr0 : 0 < t18c4radR i := t18c4radR_pos i
    have h256 := o11c7_rad_le_meso (hlev i hiS)
    have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
    have hvan : ∀ w, 4 * t18c4radR i ≤ cubicalRadius (w - i.1) →
        cubicalRadius (w - i.1) ≤ 2 * (4 * t18c4radR i) → Fz w = 0 :=
      fun w hw1 hw2 => o11c7_untouched_range f hsuppA Z Fz hF hεR hlevZ hsepZ i hi w hw1
        (by linarith)
    exact c7r_event3_of_work p D hg Fz hr0 (hWork i hiS).2.2 haDO haD0 le_rfl hqb hS (hunit i hiS)
      hvan
  exact ⟨⟨⟨⟨h2, hcap⟩, hcross⟩, fun i hi => hCert i (hZ.1 hi)⟩, hspan⟩

/-- **The survivor's outputs lie in event 4 at C7, on allowed subsets** (O11C7's full conclusion):
at every antecedent of `hlabCR` and every allowed output of a label set satisfying `Prem`, event 2
(for any of its parameters) implies event 4 at C7 with the menu cap `AUp + 2η_ε`, the crossing
constant `aD`, the bin `assemblyQ b`, the per-label certificates and the span constant `K.Λ'`. -/
def T18SurvivorEvent4C7A (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (ν aD : ℝ) (Prem : T18C7PremT p M J) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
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
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    Prem Sel ε R hR e ω u v b S0 →
    ∀ Z, S18AllowedSubset S0
      (s18Forbidden S0 t18c4zR (2 * t18MesoRadius R (c7Nν ε ν) + ε * R)) Z →
    ∀ (U : T18C4Lab p.d → Set (Space p.d)) (θ' b' c1 : ℝ) (n' : ℕ) (C' δ : ℝ),
    ω ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b Z.card Z)
      (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R θ' b' c1 n' C' δ →
    ω ∈ i11FullOutputEvent7 p D E (Sel R e) f U Z (F ε R e b Z.card Z)
      (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R θ' b' c1 n' C' δ
      (AUp + 2 * s18RecEta B₀ C ε) t18c4zR t18c4radR (fun i => 4 * t18c4radR i) aD (assemblyQ b)
      (fun i => t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) K.Λ' (fun i => (t18c4Θ Θ i).base.W)

/-- **O11C7, event-4 form**: `T18F4O11C7b`'s statement with the crossing constant `aD`
(`0 ≤ aD ≤ aO`) and the conclusion `T18SurvivorEvent4C7A`. -/
def T18F4O11C7E4b (p : Parameters) : Prop :=
  ∀ εc AHc Ku : ℝ, 0 < εc → 0 ≤ AHc → 0 ≤ Ku → ∃ Λspan : ℝ, 0 < Λspan ∧
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (_hc : ∀ r, 0 < r → 0 < c r)
    (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (ν mE : ℝ)
    (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a fb aD : ℝ)
    (_hν : 0 < ν ∧ ν < 1) (_hB₀ : 0 ≤ B₀)
    (_hD : εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))))
    (_hΛ : Λspan ≤ K.Λ') (_hmE : Λspan < 2 * mE) (_haD0 : 0 ≤ aD) (_haDO : aD ≤ aO)
    (_hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1)
    (_hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (_hfb : ∀ i w, |f i w| ≤ fb)
    (_hF : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w)
    (_hsmall : ∀ ε ∈ Ioo 0 εMax₀, ε < 1 ∧ 2 ≤ c7Nν ε ν ∧
      (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (2 : ℝ) *
        (Real.exp (p.ξ.1 * fb) * (AUp + 2 * s18RecEta B₀ C ε)) ≤ 1 / 2),
    T18SurvivorEvent4C7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f F σ θ
      εMax₀ Θ Work G Lcap ρ Ex K ν aD
      (t18PremC7b p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc Ku ν mE Work G AUp Cw bw
        r₁ n N profL v₀ wm a)

/-- **O11C7, event-4 form, is proved** (same `Λspan` as `t18F4_o11C7b`; then `o11c7_event4_at`). -/
theorem t18F4_o11C7E4b (p : Parameters) : T18F4O11C7E4b p := by
  intro εc AHc Ku hεc hAHc hKu
  obtain ⟨Λs, hΛs, hmain⟩ := t18F4_o11C7b p εc AHc Ku hεc hAHc hKu
  refine ⟨Λs, hΛs, ?_⟩
  intro D E _ c hc AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f F σ k θ v₀ εMax₀ Θ
    Work G Lcap ρ Ex aH aO K ν mE Cw bw r₁ n N profL wm a fb aD hν hB₀ hD hΛ hmE haD0 haDO hctr
    hsuppA hfb hF hsmall Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL
    hshell b hb S0 hprem Z hZ U θ' b' c1 n' C' δ h2
  have hspan := hmain D E c hc AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀
    εMax₀ Θ Work G Lcap ρ Ex aH aO K ν mE Cw bw r₁ n N profL wm a fb hν hB₀ hD hΛ hmE hctr hsuppA
    hfb hF hsmall Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b
    hb S0 hprem Z hZ
  obtain ⟨-, -, -, -, -, -, -, hWork, hCert, -, -, hunit, hC, -⟩ := hprem
  have hεR : 0 ≤ ε * R := mul_nonneg hε.1.le hR.le
  have hq0 : 0 ≤ assemblyQ b := (assemblyQ_pos b).le
  have hS : 0 ≤ i11RawUnit p c R 0 ω := (mul_pos (hc R hR) (Real.exp_pos _)).le
  exact o11c7_event4_at p D E (Sel R e) _ _ ω hgood.1.1 c f hsuppA U S0 Z (F ε R e b Z.card Z)
    (hF ε R e b Z.card Z) hεR hZ (fun i hi => (hC i hi).1) haD0 haDO hq0 hS
    (fun i hi => (hunit i hi).1) hWork hCert h2 hint hspan

/-! ## §8. The bridge to O12C7 on allowed subsets -/

/-- **O12C7 at one realization from the allowed-subset span event** (`t18o12c7_coreSpanAt`, whose
proof reads the span event only at the allowed `Z` of the target `Hsep`). -/
theorem o11c7_coreSpanAt_allowed (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (ω : Distribution p.d) (hg : ω ∈ s18GoodField p D)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (f : T18C4Lab p.d → Space p.d → ℝ) (Fof : Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (S0 : Finset (T18C4Lab p.d)) (c : ℝ → ℝ)
    {Λ' A' q Hsep : ℝ}
    (hspan : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      ω ∈ i11SpanEvent p D Sel Z (Fof Z) (cappedConstraint (0 : Space p.d) R)
        x y c R t18c4zR t18c4radR Λ' q (fun i => (t18c4Θ Θ i).base.W))
    (hΛ0 : 0 ≤ Λ') (hΛA : Λ' ≤ A')
    (hA : ∀ i ∈ S0, (t18c4Θ Θ i).base.A = A' * c (t18c4radR i)) :
    T18CoreSpanAtC7 p D ω f Sel Fof Θ S0 Hsep := by
  refine ⟨fun i => (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1),
    ?_, ?_, fun i _ => le_rfl⟩
  · intro Z hZ _
    exact t18o12_hinter_base p D Sel x y hxy hSelRel ω hg (Fof Z)
      (t18o12c7_fin_discounted p D x y ω hg (Fof Z) hfin) Z c t18c4zR t18c4radR Λ' q
      (fun i => (t18c4Θ Θ i).base.W) (hspan Z hZ)
  · intro Z hZ i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
    refine (t18o12_weightedSpan_base p D Sel x y hxy hSelRel ω hg (Fof Z)
      (t18o12c7_fin_discounted p D x y ω hg (Fof Z) hfin) Z c t18c4zR t18c4radR Λ' q
      (fun i => (t18c4Θ Θ i).base.W) (hspan Z hZ) i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2).trans ?_
    show ENNReal.ofReal (Λ' * (c (t18c4radR i) *
        Real.exp (p.ξ.1 * sphereAvg ω (t18c4radR i) i.1))) ≤
      ENNReal.ofReal ((t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))
    rw [hA i (hZ.1 hi)]
    exact t18o12c7_ofReal_span_le_budget hΛ0 hΛA

/-- **The discounted span input at C7 for the forbidden radius `2·t18MesoRadius R (c7Nν ε ν) + εR`**
(`T18DiscountedSpanInputC7` at the builder's `Hsep`, §L2 / ruling Q67). -/
def T18DiscountedSpanInputC7A (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (ν : ℝ) (Prem : T18C7PremT p M J) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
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
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    Prem Sel ε R hR e ω u v b S0 →
    T18CoreSpanAtC7 p D ω f (Sel R e) (fun Z => F ε R e b Z.card Z) Θ S0
      (2 * t18MesoRadius R (c7Nν ε ν) + ε * R)

/-- **O12C7 on allowed subsets** (`t18F4_o12C7` with O11C7's allowed-subset conclusion): the C7
contract and the allowed span event give the C7 core's span fields at the builder's `Hsep`. -/
theorem t18F4_o12C7A (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (θ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (K : T18C7Consts) (ν : ℝ) (Prem : T18C7PremT p M J)
    (hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1)
    (hS : T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ
      θ εMax₀ Θ Work G Lcap ρ Ex K ν Prem) :
    T18DiscountedSpanInputC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f F σ θ
      εMax₀ Θ Work G Lcap ρ Ex ν Prem := by
  intro Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0
    hprem
  have hS' := hS Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell
    b hb S0 hprem
  exact o11c7_coreSpanAt_allowed p D (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
    ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (t18o12_ne_of_length_pos p D _ _ ω hu huv hvL)
    (hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2)) ω hgood.1.1
    (lt_of_le_of_lt hint ENNReal.ofReal_lt_top) f (fun Z => F ε R e b Z.card Z) Θ S0 c
    hS' K.h_span.1.le K.h_span.2 (fun i _ => (hctr i.1 (i.2.1 + 1) i.2.2).hA)

/-- §L2's own-centre (C) is the per-centre (C) at `x' := z_i`, `Ku := 1`. -/
theorem o11c7_perCentre_of_own (p : Parameters) (D : Rule p) (c : ℝ → ℝ) {εc AHc R : ℝ}
    {ω : Distribution p.d} {j₀ : ℤ} (i : T18C4Lab p.d)
    (h : t18ChainEnv p D c εc AHc R ω i.1 j₀ (i.2.1 + 1)) :
    ∃ x' : Space p.d, cubicalRadius (i.1 - x') ≤ t18c4radR i ∧
      t18ChainEnv p D c εc AHc R ω x' j₀ (i.2.1 + 1) ∧
      i11RawUnit p c (t18c4radR i) x' ω ≤ 1 * i11RawUnit p c (t18c4radR i) i.1 ω := by
  refine ⟨i.1, ?_, h, by rw [one_mul]⟩
  rw [sub_self]
  have h0 : cubicalRadius (0 : Space p.d) = 0 := by simp [cubicalRadius]
  rw [h0]
  exact (t18c4radR_pos i).le

/-! ## §9. The named open producer of the escape shell (E) -/

/-- **T18F4EscC7 (OPEN; the producer of the builder premise (E))**: at a canonical `PreStrong` rule
with `Q > 0` and a rescaling profile `c` of `D`, for every `ν ∈ (0,1)`, escape constant `mE` and
failure level `q₃ > 0`, there is `ε₀ > 0` such that for `ε < ε₀`, `R > 0`, every site `z` and every
label level `j` with `64^{j+1} ≤ εR`, the probability that **no** middle shell `[s, 2s]` with
`4·64^{j+1} ≤ s ≤ t18MesoRadius R (c7Nν ε ν)/2` has `D_ω`-lower crossing `≥ mE·u(64^{j+1}, z)` is at
most `q₃`. Route: the scale ratio `s/r ≥ ε^{ν−1}/C → ∞`, and a shell crossing at radius `s` is
`≍ c(s) e^{ξ h_s(z)}` with `c(s)/c(r) ≳ (s/r)^{ξQ−o(1)}` (Q > 0) against a Gaussian ratio
`e^{ξ(h_s − h_r)}` of variance `log(s/r)`; one shell at the top scale suffices. For E's profile use the
profile bridge (`T18F4ProfileBridgeC7`), absorbing `Kc` into `mE`. Typechecked only. -/
def T18F4EscC7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
    I11RescalingProfile p D c → ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ mE q₃ : ℝ, 0 < q₃ →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R → ∀ (z : Space p.d) (j : ℤ),
      (64 : ℝ) ^ (j + 1) ≤ ε * R →
      i11Law p {ω | ¬ ∃ s : ℝ, 4 * (64 : ℝ) ^ (j + 1) ≤ s ∧ 2 * s ≤ t18MesoRadius R (c7Nν ε ν) ∧
        MiddleShellLowerCrossing (D ω).toExtMetric z s
          (mE * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)} ≤ ENNReal.ofReal q₃

/-! ## §10. Relation to C7-Core's pre-Q67 `T18F4O11C7` (`C7CoreObligations.lean`) -/

/-- Under (S) on `S0`, every `Z ⊆ S0` is allowed at the separation radius. -/
theorem o11c7_allowed_of_sep {d : ℕ} [DecidableEq (T18C4Lab d)] {S0 Z : Finset (T18C4Lab d)}
    {Hsep : ℝ} (hZ : Z ⊆ S0)
    (hsep : ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' → Hsep ≤ cubicalRadius (i.1 - i'.1)) :
    S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z := by
  refine ⟨hZ, fun a ha a' ha' hne => ?_⟩
  simp only [s18Forbidden, Finset.mem_filter, not_and, not_lt]
  intro _
  have h := hsep a' (hZ ha') a (hZ ha) (Ne.symm hne)
  simpa only [t18c4zR] using h

/-- **From the allowed-subset span event to O12C7's `T18SurvivorSpanEventC7`** (all `Z ⊆ S0`) for any
premise `Prem'` that implies `Prem` and the separation (S) on `S0`. -/
theorem o11c7_spanEventC7_of_A {p : Parameters} {D E : Rule p} [DecidableEq (T18C4Lab p.d)]
    {c : ℝ → ℝ} {AUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d}
    {hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R}
    {hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {C B₀ : ℝ} {M : ℕ} [NeZero M] {J : ℕ} {θ₀ : ℝ}
    {F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)}
    {σ : ℤ} {θ εMax₀ : ℝ} {Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d}
    {Work : Distribution p.d → Space p.d → ℤ → Prop} {G : Set ℤ} {Lcap ρ : ℝ}
    {Ex : ℝ → ℝ → Set (Distribution p.d)} {K : T18C7Consts} {ν : ℝ} {Prem Prem' : T18C7PremT p M J}
    (hPP : ∀ Sel ε R hR e ω u v b S0, Prem' Sel ε R hR e ω u v b S0 → Prem Sel ε R hR e ω u v b S0)
    (hS : ∀ Sel ε R hR e ω u v b S0, Prem' Sel ε R hR e ω u v b S0 →
      ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
        2 * t18MesoRadius R (c7Nν ε ν) + ε * R ≤ cubicalRadius (i.1 - i'.1))
    (h : T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ
      εMax₀ Θ Work G Lcap ρ Ex K ν Prem) :
    T18SurvivorSpanEventC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ εMax₀
      Θ Work G Lcap ρ Ex K Prem' :=
  fun Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b hb S0
    hprem Z hZ => h Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell
      b hb S0 (hPP _ _ _ _ _ _ _ _ _ _ hprem) Z
      (o11c7_allowed_of_sep hZ (hS _ _ _ _ _ _ _ _ _ _ hprem))

/-- **C7-Core's premise `t18c7Prem` together with (E) gives this file's premise** `t18PremC7b` at
`Ku = 1` and D3a's depth `n := c7Nν · ν` (the own centre is a per-centre chain centre,
`o11c7_perCentre_of_own`; (S) and the occupation clause are dropped). -/
theorem o11c7_premb_of_landed (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (v₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (AUp aH aO : ℝ) (K : T18C7Consts)
    (εc AHc ν mE : ℝ) (Cw bw r₁ : ℝ) (N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (ε R : ℝ) (hR : 0 < R) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (ω : Distribution p.d) (u v : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ) (S0 : Finset (T18C4Lab p.d))
    (h : t18c7Prem p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀ grid k v₀ Θ Work G AUp aH aO K εc AHc ν Cw
      bw r₁ N profL wm a Sel ε R hR e ω u v b S0)
    (hE : c7EscapeShell p D c ν mE ε R ω S0) :
    t18PremC7b p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc 1 ν mE Work G AUp Cw bw r₁
      (fun ε => c7Nν ε ν) N profL v₀ wm a Sel ε R hR e ω u v b S0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hC, -, -⟩ := h
  unfold t18PremC7b T18CoreBuilderPremC7b
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    fun i hi => ⟨(hC i hi).2, o11c7_perCentre_of_own p D c i (hC i hi).1⟩, hE⟩

/-- C7-Core's premise `t18c7Prem` carries (S) on `S0`. -/
theorem o11c7_sep_of_landed (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (v₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (AUp aH aO : ℝ) (K : T18C7Consts)
    (εc AHc ν : ℝ) (Cw bw r₁ : ℝ) (N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (ε R : ℝ) (hR : 0 < R) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (ω : Distribution p.d) (u v : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ) (S0 : Finset (T18C4Lab p.d))
    (h : t18c7Prem p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀ grid k v₀ Θ Work G AUp aH aO K εc AHc ν Cw
      bw r₁ N profL wm a Sel ε R hR e ω u v b S0) :
    ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      2 * t18MesoRadius R (c7Nν ε ν) + ε * R ≤ cubicalRadius (i.1 - i'.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hS, -⟩ := h
  exact hS

/-- **This file's O11C7 gives the landed O11C7's conclusion on the landed premise plus (E)**: the
allowed-subset span event for `t18PremC7b` (at `Ku = 1`, `n := c7Nν · ν`) implies O12C7's
`T18SurvivorSpanEventC7` (every `Z ⊆ S0`) for the premise `t18c7Prem ∧ c7EscapeShell`. So
`T18F4O11C7b` implies C7-Core's `T18F4O11C7` with (E) added to `t18c7Prem` (given `T18F4O11C7b`'s
own hypotheses). -/
theorem o11c7_landed_of_b (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (εc AHc ν mE : ℝ)
    (Cw bw r₁ : ℝ) (N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ)
    (h : T18SurvivorSpanEventC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ
      εMax₀ Θ Work G Lcap ρ Ex K ν
      (t18PremC7b p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc 1 ν mE Work G AUp Cw
        bw r₁ (fun ε => c7Nν ε ν) N profL v₀ wm a)) :
    T18SurvivorSpanEventC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ F σ θ εMax₀
      Θ Work G Lcap ρ Ex K
      (fun Sel ε R hR e ω u v b S0 =>
        t18c7Prem p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀ grid k v₀ Θ Work G AUp aH aO K εc AHc ν Cw bw
          r₁ N profL wm a Sel ε R hR e ω u v b S0 ∧ c7EscapeShell p D c ν mE ε R ω S0) :=
  o11c7_spanEventC7_of_A
    (fun Sel ε R hR e ω u v b S0 hP => o11c7_premb_of_landed p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀
      grid k v₀ Θ Work G AUp aH aO K εc AHc ν mE Cw bw r₁ N profL wm a Sel ε R hR e ω u v b S0
      hP.1 hP.2)
    (fun Sel ε R hR e ω u v b S0 hP => o11c7_sep_of_landed p D E c pt₁ pt₂ hpt₁ hpt₂ C B₀ M J θ₀
      grid k v₀ Θ Work G AUp aH aO K εc AHc ν Cw bw r₁ N profL wm a Sel ε R hR e ω u v b S0 hP.1)
    h

end PositiveQMetric

end

#print axioms PositiveQMetric.o11c7_le_rad_of_not_mem_obox
#print axioms PositiveQMetric.o11c7_mem_annulus
#print axioms PositiveQMetric.o11c7_rad_le_meso
#print axioms PositiveQMetric.o11c7_untouched_range
#print axioms PositiveQMetric.c7_untouched
#print axioms PositiveQMetric.o11c7_sep_of_allowed
#print axioms PositiveQMetric.o11c7_untouched_range_at
#print axioms PositiveQMetric.c7_untouched_at
#print axioms PositiveQMetric.o11c7_profileSum_abs_le
#print axioms PositiveQMetric.o11c7_mesoRadius_le2
#print axioms PositiveQMetric.o11c7_closure_sub
#print axioms PositiveQMetric.o11c7_depth_ge
#print axioms PositiveQMetric.o11c7_pow_le
#print axioms PositiveQMetric.o11c7_terminal
#print axioms PositiveQMetric.o11c7_span_at
#print axioms PositiveQMetric.o11c7_unitPath_facts
#print axioms PositiveQMetric.o11c7_cross_time
#print axioms PositiveQMetric.o11c7_nonInterleave
#print axioms PositiveQMetric.o11c7_len_le
#print axioms PositiveQMetric.o11c7_spanEvent_at
#print axioms PositiveQMetric.T18SurvivorSpanEventC7A.mono
#print axioms PositiveQMetric.o11c7_base_endpoints
#print axioms PositiveQMetric.t18F4_o11C7b
#print axioms PositiveQMetric.o11c7_event4_at
#print axioms PositiveQMetric.t18F4_o11C7E4b
#print axioms PositiveQMetric.o11c7_coreSpanAt_allowed
#print axioms PositiveQMetric.t18F4_o12C7A
#print axioms PositiveQMetric.o11c7_perCentre_of_own
#print axioms PositiveQMetric.o11c7_allowed_of_sep
#print axioms PositiveQMetric.o11c7_spanEventC7_of_A
#print axioms PositiveQMetric.o11c7_premb_of_landed
#print axioms PositiveQMetric.o11c7_sep_of_landed
#print axioms PositiveQMetric.o11c7_landed_of_b
