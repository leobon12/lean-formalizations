import PositiveQMetric.S18.C7CoreObligations
import PositiveQMetric.S18.O9PC
import PositiveQMetric.S18.O11C7
import PositiveQMetric.S18.O14C7
import PositiveQMetric.S18.O1C7Asm
import PositiveQMetric.S18.O1CertS

/-!
# C7-Rev3: field 4's corrected list at C7 (QAUDIT-9 §K‴; AUD-KS-1, AUD-KS-2, ruling Q67)

The landed list `T18F4ObligationsC7` (`C7CoreObligations.lean`, d6b220dc7) is pre-Q67: its O11/O13
premise `t18c7Prem` carries the separation (S) (EXCESS, AUD-KS-2 F1) and the chain environment at the
label's own centre, and it lists the retired O9-Pt. This file states the corrected list with the
pieces landed since (O9-PC 065326a8d, O11C7b 868edb1df, O14C7 81ef88857, O1C7-Asm 45fd43a7b,
O1-CertS 2d5a6fb1f) and proves the one link between them that was missing.

**The missing link.** O9-PC's consumer form (`o9pc_hchainPt`, `Env := o9pcLabelEnv`) gives, at each
selected label `(z, j)`, a grid centre `y` with `|z − y|_∞ < r` and chain sum at `y` at most `AHc·u(r, z)`
— the label's **own** unit (S15's dense unit clause is folded into O9-PC's envelope). O11C7b's (C)
asks instead for the chain environment at `y` in `y`'s unit **and** a comparison `u(r, y) ≤ Ku·u(r, z)`;
the site form does not give that comparison (it would need a separate dense unit-comparison event).
The site form is all the span engine needs: with the per-label constant `AH_i := AHc·u(r, z)/u(r, y)`,
`t18ChainEnv` holds at `y` and `AH_i·u(r, y) = AHc·u(r, z)` (`c7r3_chainEnv_of_site`). So O11C7 is
restated and **proved** with (C) in site form (`T18F4O11C7pc`, `t18F4_o11C7pc`, the proof of
`t18F4_o11C7b` with `Λspan = AHc + 1`); the Ku form implies the site form at `AHc·Ku`
(`c7r3_site_of_chainEnv_Ku`), and O9-PC's label environment gives it (`c7r3_site_of_labelEnv`).

Contents.
* §1 the site-form link: `c7r3_chainEnv_of_site`, `c7r3_site_of_chainEnv_Ku`, `c7r3_site_of_labelEnv`.
* §2 `c7r3_spanEvent_at_site` (`o11c7_spanEvent_at` with (C) in site form).
* §3 the corrected builder premise `T18CoreBuilderPremC7pc` / `t18PremC7pc`: O11C7b's premise with (C)
  in site form at `j + 2` below the mesoscopic top (O13's `4r`-box span reads the chain one level up)
  and O17's occupation event `c7OccEvent … AHo` added (O13's path arm clause reads it);
  `c7r3_premPc_of_premB`.
* §4 `T18F4O11C7pc` + `t18F4_o11C7pc`, event-4 form `T18F4O11C7E4pc` + `t18F4_o11C7E4pc`.
* §5 D3a's window at the mesoscopic depth (AUD-KS-1 F2): `c7r3_pow_ge`, `c7r3_meso_le`, `c7N₂`,
  `c7r3_window_cover`, `c7r3_hwin` (the new gate premise `hwin` is satisfiable at `N := c7N₂`).
* §6 `hEx` re-split at the ε-dependent depth: `c7r3Ex` (`t18ExR5` ∪ O9-PC's event), `c7r3Ex_real_le`.
* §7 the corrected list: `T18F4O13C7b`, `T18F4O12C7A`, `T18F4O14C7L`, `T18F4RecountC7b`,
  `T18F4O16C7b`, **`T18F4ObligationsC7b`** (open: O1's construction input, EscC7, O13C7b, O16C7b),
  `T18F4ObligationsC7b.recount`, **`s18_asm5PairPredecessorField_of_obligationsC7b`**.

Report: `planning/reports/C7-Design.md` §7.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. The site-form chain clause -/

/-- **A site-form chain bound is a chain environment at the centre with the label's own constant**
(deterministic): if the chain sum at `y` to level `J` is `≤ AHc·u(64^J, g)`, then `t18ChainEnv` holds at
`y` with `AH := AHc·u(64^J, g)/u(64^J, y)`, and `AH·u(64^J, y) = AHc·u(64^J, g)`. -/
theorem c7r3_chainEnv_of_site (p : Parameters) (D : Rule p) (c : ℝ → ℝ) {εc AHc R : ℝ}
    {h : Distribution p.d} {y g : Space p.d} {j₀ J : ℤ}
    (hy : 0 < i11RawUnit p c ((64 : ℝ) ^ J) y h)
    (hsum : o9pcChainSum p D c εc R h y j₀ J ≤
      ENNReal.ofReal (AHc * i11RawUnit p c ((64 : ℝ) ^ J) g h)) :
    t18ChainEnv p D c εc
      (AHc * i11RawUnit p c ((64 : ℝ) ^ J) g h / i11RawUnit p c ((64 : ℝ) ^ J) y h) R h y j₀ J := by
  rw [o9pc_chainEnv_iff, div_mul_cancel₀ _ hy.ne']
  exact hsum

/-- **The unit-comparison form gives the site form** (deterministic): `t18ChainEnv` at `x'` with `AHc`
and `u(64^J, x') ≤ Ku·u(64^J, g)` bound the chain sum at `x'` by `(AHc·Ku)·u(64^J, g)`. So the site
form of (C) is weaker than O11C7b's. -/
theorem c7r3_site_of_chainEnv_Ku (p : Parameters) (D : Rule p) (c : ℝ → ℝ) {εc AHc Ku R : ℝ}
    {h : Distribution p.d} {x' g : Space p.d} {j₀ J : ℤ} (hAHc : 0 ≤ AHc)
    (henv : t18ChainEnv p D c εc AHc R h x' j₀ J)
    (hKu : i11RawUnit p c ((64 : ℝ) ^ J) x' h ≤ Ku * i11RawUnit p c ((64 : ℝ) ^ J) g h) :
    o9pcChainSum p D c εc R h x' j₀ J ≤
      ENNReal.ofReal (AHc * Ku * i11RawUnit p c ((64 : ℝ) ^ J) g h) := by
  refine ((o9pc_chainEnv_iff D c εc AHc R h x' j₀ J).mp henv).trans (ENNReal.ofReal_le_ofReal ?_)
  calc AHc * i11RawUnit p c ((64 : ℝ) ^ J) x' h ≤ AHc * (Ku * i11RawUnit p c ((64 : ℝ) ^ J) g h) :=
        mul_le_mul_of_nonneg_left hKu hAHc
    _ = AHc * Ku * i11RawUnit p c ((64 : ℝ) ^ J) g h := by ring

/-- **O9-PC's label environment gives the site-form (C)** (deterministic): in the band
`9R/8 ≤ |g|_∞ ≤ 15R/8`, `o9pcLabelEnv` at the depth `c7Nν ε ν` provides a centre `x'` within `64^J` of
`g` whose chain sum to the mesoscopic top is `≤ AH·u(64^J, g)`. -/
theorem c7r3_site_of_labelEnv {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {εc AH ε ν R : ℝ}
    {h : Distribution p.d} {g : Space p.d} {J : ℤ}
    (H : o9pcLabelEnv p D c εc AH (c7Nν ε ν) ε R h g J)
    (h1 : 9 * R / 8 ≤ cubicalRadius g) (h2 : cubicalRadius g ≤ 15 * R / 8) :
    ∃ x' : Space p.d, cubicalRadius (g - x') ≤ (64 : ℝ) ^ J ∧
      o9pcChainSum p D c εc R h x' (t18MesoLevel R (c7Nν ε ν)) J ≤
        ENNReal.ofReal (AH * i11RawUnit p c ((64 : ℝ) ^ J) g h) := by
  obtain ⟨y, -, hy, hs⟩ := H h1 h2
  exact ⟨y, hy.le, hs⟩

/-! ## §2. The span event at one realization, site form -/

/-- **O11C7's span event at one realization, site form** (`o11c7_spanEvent_at` with (C) as O9-PC
delivers it; the proof is `o11c7_spanEvent_at`'s with the per-label constant `AH_i := AHc·u_i/u(r_i, x')`).
At a good field `ω` with the menu cap `D_ω[K](x, y) ≤ Mcap·u_R(0)`, for an allowed subset `Z` of `S0`
at `Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR` and every selected label `i ∈ Z`:
* (D3a) `r_i ≤ εR`, both menu points `> R/16` from `z_i`, `R ≤ ρ(z_i) ≤ 2R`;
* the unit bin `q_b u_R(0) ≤ u_i ≤ 2 q_b u_R(0)`;
* (C, per-centre, **site form**) `i.2.1 + 1 < t18MesoLevel R (c7Nν ε ν)` and a chain centre `x'`
  with `ρ(z_i − x') ≤ r_i` whose chain sum to the mesoscopic top is `≤ AHc·u_i` — the label's own
  unit (O9-PC's `o9pcLabelEnv`), with no unit comparison between `x'` and `z_i`;
* (E) an escape shell `[s, 2s]`, `4r_i ≤ s`, `2s ≤ t18MesoRadius`, with `D_ω`-crossing `≥ mE·u_i`;
then `ω` lies in the span event of `F_Z` with span constant `Λ' ≥ AHc + 1`, provided
`AHc + 1 < 2·mE`, (D), the depth `c7Nν ε ν ≥ 2` and the smallness
`64^{3(B₀+2)/(1−ν)} ε² e^{ξ fb} Mcap ≤ 1/2`. -/
theorem c7r3_spanEvent_at_site (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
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
    {ε ν B₀ εc AHc mE Λ' qb : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hB₀ : 0 ≤ B₀) (hN2 : 2 ≤ c7Nν ε ν) (hεc : 0 < εc) (hAHc : 0 ≤ AHc)
    (hD : εc / (1 + εc) ≤ (64 : ℝ) ^ (-((B₀ + 2) / (1 - ν))))
    (hsmall : (64 : ℝ) ^ (3 * ((B₀ + 2) / (1 - ν))) * ε ^ (2 : ℝ) *
      (Real.exp (p.ξ.1 * fb) * Mcap) ≤ 1 / 2)
    (hqb : ε ^ B₀ / 2 ≤ qb) (hΛ : AHc + 1 ≤ Λ') (hmE : AHc + 1 < 2 * mE)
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
        o9pcChainSum p D c εc R ω x' (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ≤
          ENNReal.ofReal (AHc * i11RawUnit p c (t18c4radR i) i.1 ω))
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
  simp only [i11SpanEvent, mem_ofPred_eq]
  intro i hi
  have hiS := hZ.1 hi
  obtain ⟨hlev, x', hx'i, hsum⟩ := hC i hiS
  obtain ⟨hrε, hxR, hyR, hz1, hz2⟩ := hlab i hiS
  have hr0 : 0 < t18c4radR i := t18c4radR_pos i
  have hu0 : 0 < i11RawUnit p c (t18c4radR i) i.1 ω := mul_pos (hc _ hr0) (Real.exp_pos _)
  have h256 : 256 * t18c4radR i ≤ meso := o11c7_rad_le_meso hlev
  have hrr : t18c4radR i = (64 : ℝ) ^ (i.2.1 + 1) := rfl
  -- the site-form chain clause read as `t18ChainEnv` at `x'` with the label's own constant
  have hux' : 0 < i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) x' ω :=
    mul_pos (hc _ (zpow_pos (by norm_num) _)) (Real.exp_pos _)
  obtain ⟨AHi, hAHi⟩ : ∃ a : ℝ, a = AHc * i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω /
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) x' ω := ⟨_, rfl⟩
  have hAHi0 : 0 ≤ AHi := by rw [hAHi]; exact div_nonneg (mul_nonneg hAHc hu0.le) hux'.le
  have henv : t18ChainEnv p D c εc AHi R ω x' (t18MesoLevel R N) (i.2.1 + 1) := by
    rw [hAHi]; exact c7r3_chainEnv_of_site p D c hux' hsum
  have hAK : AHi * i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) x' ω =
      AHc * i11RawUnit p c (t18c4radR i) i.1 ω := by
    rw [hAHi]; exact div_mul_cancel₀ _ hux'.ne'
  -- |F_Z| ≤ fb
  have hfb0 : 0 ≤ fb := (abs_nonneg _).trans (hfb i 0)
  have hFb : ∀ w, |Fz w| ≤ fb := fun w => by
    rw [hF]; exact o11c7_profileSum_abs_le f hsuppA hfb hfb0 Z hεR hlevZ hsepZ w
  -- the chain at `x'`
  have hF0 := c7_untouched_at f hsuppA S0 Z Fz hF hεR (fun a ha => (hC a ha).1) hZ i hi x' hx'i
  have hWx' : W i ⊆ s18CBall x' (4 * (64 : ℝ) ^ (i.2.1 + 1)) := by
    intro w hw
    have h1 := hWin i hiS hw
    simp only [mem_ofPred_eq] at h1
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
  have hspan0 := o11c7_span_at p D Sel x y hxy hSelRel ω hg Fz hfin c hc εc AHi hεc hAHi0 N x'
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
      τ₂ - τ₁ ≤ (AHc + 1) * i11RawUnit p c (t18c4radR i) i.1 ω := by
    intro τ₁ h1 τ₂ h2 hv1 hv2
    have hb := hspan0 τ₁ h1 τ₂ h2 hv1 hv2
    have : (AHc + 1) * i11RawUnit p c (t18c4radR i) i.1 ω =
        AHc * i11RawUnit p c (t18c4radR i) i.1 ω + i11RawUnit p c (t18c4radR i) i.1 ω := by
      ring
    rw [this]
    linarith [hAK]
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
      simp only [mem_ofPred_eq] at this
      linarith
    have hout : 2 * s ≤ cubicalRadius (P τ₂ - i.1) := by
      have hi'S := hZ.1 hi'
      have h1' := o11c7_closure_sub (hWin i' hi'S) hv2
      simp only [mem_ofPred_eq] at h1'
      have hm' := o11c7_rad_le_meso (hlevZ i' hi')
      have hrr' : t18c4radR i' = (64 : ℝ) ^ (i'.2.1 + 1) := rfl
      have hs := hsepZ i hi i' hi' hne
      have h4 := cubicalRadius_sub_le i.1 (P τ₂) i'.1
      rw [cubicalRadius_sub_comm i.1 (P τ₂)] at h4
      linarith
    exact o11c7_nonInterleave _ P hPc hdist i.1 hs0 hcross'
      (Λu := (AHc + 1) * i11RawUnit p c (t18c4radR i) i.1 ω) (by nlinarith) h1 h3 h12 h23
      (htot τ₁ h1 τ₃ h3 hv1 hv3) (hin _ hv1) hout (hin _ hv3)

/-! ## §3. The corrected builder premise -/

/-- **The corrected C7 builder premise on a label set** (QAUDIT-9 §K‴; `T18CoreBuilderPremC7b` of
`O11C7.lean` with two changes): the gate builder's premises with C7's working predicate `t18WorkC7`,
without the per-`S0` separation (S) (ruling Q67: the separation lives in the allowed subsets,
`Hsep = 2·t18MesoRadius R (c7Nν ε ν) + εR`), with
* (C, per-centre, **site form**) the label two levels below the mesoscopic top (O13's `4r`-box span
  reads the chain one level up) and a fixed chain centre `x'` within `r_i` of the label centre whose
  chain sum to the top is `≤ AHc·u(r_i, z_i)` — the label's own unit, as O9-PC's `o9pcLabelEnv`
  delivers it (`c7r3_site_of_labelEnv`); no unit comparison between `x'` and `z_i`;
* (E) an untouched escape shell: some `s ∈ [4r_i, t18MesoRadius/2]` whose middle shell `[s, 2s]` has
  `D_ω`-lower crossing `≥ mE·u(r_i, z_i)` (O11C7's non-interleaving input, producer `T18F4EscC7`);
* (O) O17's occupation event `c7OccEvent … AHo` at every label (O13's path arm clause; O11C7 does not
  read it). -/
def T18CoreBuilderPremC7pc (p : Parameters) (D E : Rule p) (ω : Distribution p.d) (R : ℝ) (k : ℕ)
    (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (εc AHc AHo ν mE : ℝ) (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ)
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
  -- (C), per-centre, site form (C7-Rev3: what O9-PC's `o9pcLabelEnv` delivers)
  (∀ i ∈ S0, i.2.1 + 2 < t18MesoLevel R (c7Nν ε ν) ∧
    ∃ x' : Space p.d, cubicalRadius (i.1 - x') ≤ t18c4radR i ∧
      o9pcChainSum p D c εc R ω x' (t18MesoLevel R (c7Nν ε ν)) (i.2.1 + 1) ≤
        ENNReal.ofReal (AHc * i11RawUnit p c (t18c4radR i) i.1 ω)) ∧
  -- (E), the escape shell
  c7EscapeShell p D c ν mE ε R ω S0 ∧
  -- (O), O17's occupation event at the `4r`-box span constant `AHo` (O13's path arm clause)
  (∀ i ∈ S0, ω ∈ c7OccEvent p D c K AHo i.1 (t18c4radR i))

/-- The C7 builder premise as read at one antecedent of `hlabCR` (O12C7's `T18C7PremT`), with the
gate's instantiation (`AH := AUp`, `r₀ := r₁R`, `N n` at `ε`, the base common path, `Ccmp := C`,
`Lc :=` the base length). -/
def t18PremC7pc (p : Parameters) (D E : Rule p) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ)
    (K : T18C7Consts) (εc AHc AHo ν mE : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (G : Set ℤ) (AUp Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (v₀ wm a : ℝ) :
    T18C7PremT p M J :=
  fun Sel ε R hR e ω u v b S0 =>
    T18CoreBuilderPremC7pc p D E ω R k c Θ aH aO K εc AHc AHo ν mE (Work ω) G AUp ε Cw bw (r₁ * R)
      (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)

/-- **O11C7b's premise gives the site-form premise** at `AHc·Ku` ((C) by `c7r3_site_of_chainEnv_Ku`),
given the two conjuncts the corrected premise adds: the level `j + 2` below the mesoscopic top and
O17's occupation event. -/
theorem c7r3_premPc_of_premB (p : Parameters) (D E : Rule p)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (k : ℕ) (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ)
    (K : T18C7Consts) (εc AHc Ku AHo ν mE : ℝ) (hAHc : 0 ≤ AHc)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (AUp Cw bw r₁ : ℝ)
    (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (v₀ wm a : ℝ)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (ε R : ℝ) (hR : 0 < R) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (ω : Distribution p.d) (u v : ℝ)
    (b : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ) (S0 : Finset (T18C4Lab p.d))
    (h : t18PremC7b p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc Ku ν mE Work G AUp Cw
      bw r₁ n N profL v₀ wm a Sel ε R hR e ω u v b S0)
    (hlev2 : ∀ i ∈ S0, i.2.1 + 2 < t18MesoLevel R (c7Nν ε ν))
    (hocc : ∀ i ∈ S0, ω ∈ c7OccEvent p D c K AHo i.1 (t18c4radR i)) :
    t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc (AHc * Ku) AHo ν mE Work G AUp
      Cw bw r₁ n N profL v₀ wm a Sel ε R hR e ω u v b S0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hC, hE⟩ := h
  unfold t18PremC7pc T18CoreBuilderPremC7pc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun i hi => ⟨hlev2 i hi, ?_⟩, hE, hocc⟩
  obtain ⟨-, x', hx', henv, hKu⟩ := hC i hi
  exact ⟨x', hx', c7r3_site_of_chainEnv_Ku p D c hAHc henv hKu⟩

/-! ## §4. O11C7 with the site-form chain clause -/

/-- **O11C7, site form** (QAUDIT-9 §K‴; `T18F4O11C7b` with the corrected premise). Binder order: the
chain constants `εc AHc` first, then `∃ Λspan > 0` (`:= AHc + 1`,
`fb`-free and `K`-free by order), then everything else, with `Λspan ≤ K.Λ'`. Premises: (D) `hD`; the
record's support `hsuppA`, bound `hfb` and sum `hF` for the profiles; the C7 contract `hctr` (window
`W ⊆ {ρ < 2r}`); the escape constant `Λspan < 2·mE`; and the smallness of `εMax₀`
(`ε < 1`, depth `c7Nν ε ν ≥ 2`, `64^{3(B₀+2)/(1−ν)} ε² e^{ξ fb}(AUp + 2η_ε) ≤ 1/2`). Conclusion: the
survivor's span event on allowed subsets, for the corrected premise `t18PremC7pc`. -/
def T18F4O11C7pc (p : Parameters) : Prop :=
  ∀ εc AHc : ℝ, 0 < εc → 0 ≤ AHc → ∃ Λspan : ℝ, 0 < Λspan ∧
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
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO AHo : ℝ) (K : T18C7Consts) (ν mE : ℝ)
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
      (t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp Cw bw
        r₁ n N profL v₀ wm a)

/-- **O11C7, site form, is proved** (`t18F4_o11C7b`'s proof verbatim) (given its premises; the escape shell (E) is a builder premise, produced by the
named open obligation `T18F4EscC7`). At each antecedent and allowed `Z`: the realization facts as in
`t18F4_o12C7`; from the premise, D3a's label (`r_i ≤ εR` from `i.2.1 + 1 ∈ scaleWin`, the base path's
endpoints `R/16`-far), the unit bin, (C) and (E); the window from the contract (`K.ρc = 2`); then
`c7r3_spanEvent_at_site` with `Λspan = AHc + 1`, `Mcap = AUp + 2η_ε` and `t18pdc3c_assemblyQ_ge`. -/
theorem t18F4_o11C7pc (p : Parameters) : T18F4O11C7pc p := by
  intro εc AHc hεc hAHc
  refine ⟨AHc + 1, by positivity, ?_⟩
  intro D E _ c hc AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f F σ k θ v₀ εMax₀ Θ
    Work G Lcap ρ Ex aH aO AHo K ν mE Cw bw r₁ n N profL wm a fb hν hB₀ hD hΛ hmE hctr hsuppA hfb hF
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
  obtain ⟨-, -, -, -, -, -, hD3a, -, -, -, -, hunit, hC, hE, -⟩ := hprem
  have hρc : K.ρc = 2 := K.h_band.2.1
  refine c7r3_spanEvent_at_site p D (Sel R e) hR x y hxy hSelRel ω hg c hc hint f hsuppA hfb S0 Z
    (F ε R e b Z.card Z) (hF ε R e b Z.card Z) hε.1 hε1 hν.1 hν.2 hB₀ hN2 hεc hAHc hD hsm
    (t18pdc3c_assemblyQ_ge hB₀ hε.1 hε1 hb) hΛ hmE _ ?_ hZ ?_ hunit
    (fun i hi => ⟨by have := (hC i hi).1; omega, (hC i hi).2⟩) hE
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

/-- **O11C7, event-4 form**: `T18F4O11C7pc`'s statement with the crossing constant `aD`
(`0 ≤ aD ≤ aO`) and the conclusion `T18SurvivorEvent4C7A`. -/
def T18F4O11C7E4pc (p : Parameters) : Prop :=
  ∀ εc AHc : ℝ, 0 < εc → 0 ≤ AHc → ∃ Λspan : ℝ, 0 < Λspan ∧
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
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO AHo : ℝ) (K : T18C7Consts) (ν mE : ℝ)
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
      (t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp Cw bw
        r₁ n N profL v₀ wm a)

/-- **O11C7, event-4 form, is proved** (same `Λspan` as `t18F4_o11C7pc`; then `o11c7_event4_at`). -/
theorem t18F4_o11C7E4pc (p : Parameters) : T18F4O11C7E4pc p := by
  intro εc AHc hεc hAHc
  obtain ⟨Λs, hΛs, hmain⟩ := t18F4_o11C7pc p εc AHc hεc hAHc
  refine ⟨Λs, hΛs, ?_⟩
  intro D E _ c hc AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M _ J θ₀ grid f F σ k θ v₀ εMax₀ Θ
    Work G Lcap ρ Ex aH aO AHo K ν mE Cw bw r₁ n N profL wm a fb aD hν hB₀ hD hΛ hmE haD0 haDO hctr
    hsuppA hfb hF hsmall Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL
    hshell b hb S0 hprem Z hZ U θ' b' c1 n' C' δ h2
  have hspan := hmain D E c hc AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀
    εMax₀ Θ Work G Lcap ρ Ex aH aO AHo K ν mE Cw bw r₁ n N profL wm a fb hν hB₀ hD hΛ hmE hctr hsuppA
    hfb hF hsmall Sel hSel ε hε R hR hdens ω hmenu hbad hgood e he hint hcmp u v hu huv hvL hshell b
    hb S0 hprem Z hZ
  obtain ⟨-, -, -, -, -, -, -, hWork, hCert, -, -, hunit, hC, -, -⟩ := hprem
  have hεR : 0 ≤ ε * R := mul_nonneg hε.1.le hR.le
  have hq0 : 0 ≤ assemblyQ b := (assemblyQ_pos b).le
  have hS : 0 ≤ i11RawUnit p c R 0 ω := (mul_pos (hc R hR) (Real.exp_pos _)).le
  exact o11c7_event4_at p D E (Sel R e) _ _ ω hgood.1.1 c f hsuppA U S0 Z (F ε R e b Z.card Z)
    (hF ε R e b Z.card Z) hεR hZ (fun i hi => by have := (hC i hi).1; omega) haD0 haDO hq0 hS
    (fun i hi => (hunit i hi).1) hWork hCert h2 hint hspan

/-! ## §5. D3a's window at the mesoscopic depth (AUD-KS-1 F2) -/

/-- `64^{c7Nν ε ν} ≥ ε^{−ν}`. -/
theorem c7r3_pow_ge {ε ν : ℝ} (hε : 0 < ε) : (ε ^ ν)⁻¹ ≤ (64 : ℝ) ^ (c7Nν ε ν) := by
  rw [← Real.rpow_natCast]
  calc (ε ^ ν)⁻¹ = (ε⁻¹) ^ ν := (Real.inv_rpow hε.le ν).symm
    _ = (64 : ℝ) ^ (ν * Real.logb 64 ε⁻¹) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
          Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε)]
    _ ≤ (64 : ℝ) ^ ((c7Nν ε ν : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

/-- **The mesoscopic radius is at most `4ε^ν R`.** -/
theorem c7r3_meso_le {ε ν R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    t18MesoRadius R (c7Nν ε ν) ≤ 4 * (ε ^ ν * R) := by
  have h1 := (o15ex_j0_bounds hR (c7Nν ε ν)).1
  have h2 := c7r3_pow_ge (ν := ν) hε
  have hεν : 0 < ε ^ ν := Real.rpow_pos_of_pos hε ν
  have h64 : (0 : ℝ) < (64 : ℝ) ^ (c7Nν ε ν) := pow_pos (by norm_num) _
  have h3 : R / (64 : ℝ) ^ (c7Nν ε ν) ≤ ε ^ ν * R := by
    rw [div_le_iff₀ h64]
    have hR' : R = ε ^ ν * R * (ε ^ ν)⁻¹ := by field_simp
    calc R = ε ^ ν * R * (ε ^ ν)⁻¹ := hR'
      _ ≤ ε ^ ν * R * (64 : ℝ) ^ (c7Nν ε ν) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hεν.le hR.le)
  unfold t18MesoRadius
  linarith

/-- **D3a's window depth at the mesoscopic scale** (AUD-KS-1 F2: `N₂(ε) ≈ ν·log_b ε⁻¹`); D3a's
occupation depth is then `n₂ = ⌈θ N₂⌉ − k₀`, a separate function of `ε`. -/
def c7N₂ (bw r₁ ε ν : ℝ) : ℕ := ⌊Real.logb bw (r₁ / (11 * ε ^ ν))⌋₊

/-- **The window cube at depth `c7N₂` covers the builder's separation radius**:
`2·t18MesoRadius R (c7Nν ε ν) + 3εR ≤ r₁R/bw^{c7N₂}` (the O13 gate's `hwin`), for `bw > 1`,
`0 < ε ≤ 1`, `ν ≤ 1` and `11ε^ν ≤ r₁`. -/
theorem c7r3_window_cover {bw r₁ ε ν R : ℝ} (hbw : 1 < bw) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hν1 : ν ≤ 1) (hR : 0 < R) (hsmall : 11 * ε ^ ν ≤ r₁) :
    2 * t18MesoRadius R (c7Nν ε ν) + 3 * (ε * R) ≤ r₁ * R / bw ^ c7N₂ bw r₁ ε ν := by
  have hεν : 0 < ε ^ ν := Real.rpow_pos_of_pos hε ν
  have hεle : ε ≤ ε ^ ν := by
    have := Real.rpow_le_rpow_of_exponent_ge hε hε1 hν1
    rwa [Real.rpow_one] at this
  have hr₁ : 0 < r₁ := by linarith
  have h11 : 0 < 11 * ε ^ ν := by linarith
  have hx : 0 < r₁ / (11 * ε ^ ν) := div_pos hr₁ h11
  have hlog0 : 0 ≤ Real.logb bw (r₁ / (11 * ε ^ ν)) :=
    Real.logb_nonneg hbw ((one_le_div h11).mpr hsmall)
  have hpow : bw ^ c7N₂ bw r₁ ε ν ≤ r₁ / (11 * ε ^ ν) := by
    rw [← Real.rpow_natCast]
    calc bw ^ ((c7N₂ bw r₁ ε ν : ℕ) : ℝ) ≤ bw ^ Real.logb bw (r₁ / (11 * ε ^ ν)) :=
          Real.rpow_le_rpow_of_exponent_le hbw.le (Nat.floor_le hlog0)
      _ = r₁ / (11 * ε ^ ν) := Real.rpow_logb (by linarith) hbw.ne' hx
  have hpos : 0 < bw ^ c7N₂ bw r₁ ε ν := pow_pos (by linarith) _
  have hcov : 11 * (ε ^ ν * R) ≤ r₁ * R / bw ^ c7N₂ bw r₁ ε ν := by
    rw [le_div_iff₀ hpos]
    calc 11 * (ε ^ ν * R) * bw ^ c7N₂ bw r₁ ε ν ≤ 11 * (ε ^ ν * R) * (r₁ / (11 * ε ^ ν)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = r₁ * R := by
          rw [mul_div_assoc', div_eq_iff h11.ne']
          ring
  have hm := c7r3_meso_le (ν := ν) hε hR
  have hεR : ε * R ≤ ε ^ ν * R := mul_le_mul_of_nonneg_right hεle hR.le
  linarith

/-- **The O13 gate's window premise `hwin` holds at `N := c7N₂ bw r₁ · ν`** once
`11·εMax₀^ν ≤ r₁` (`0 ≤ ν ≤ 1`, `εMax₀ ≤ 1`, `bw > 1`): the restated `hwin` is not vacuous. -/
theorem c7r3_hwin {bw r₁ ν εMax₀ : ℝ} (hbw : 1 < bw) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hεM : εMax₀ ≤ 1) (hsmall : 11 * εMax₀ ^ ν ≤ r₁) :
    ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      2 * t18MesoRadius R (c7Nν ε ν) + 3 * (ε * R) ≤ r₁ * R / bw ^ c7N₂ bw r₁ ε ν := by
  intro ε hε R hR
  have hle : ε ^ ν ≤ εMax₀ ^ ν := Real.rpow_le_rpow hε.1.le hε.2.le hν0
  exact c7r3_window_cover hbw hε.1 (hε.2.le.trans hεM) hν1 hR (by linarith)

/-! ## §6. `hEx` re-split at the ε-dependent depth (AUD-KS-1 F2, AUD-KS-2) -/

/-- **The record's exceptional event at C7**: `t18ExR5` (macro, the two shell families of D3a, O9-ν's
chain member at depth `N`, the unit floor) together with O9-PC's per-centre event at depth `N`, shift
`1` (the selection's chain clause). At the record `N := c7Nν ε ν` and the shell depths `N₁`, `N₂ :=
c7N₂ …` vary with `ε`; every member's bound is uniform in its depth (`t18o10_shellDensityL_R_two`,
`o9nu_holds`, `o9pc_holds_E` with `o9pc_event_anti`). -/
def c7r3Ex (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ : ℕ)
    (εc AHν AHpc : ℝ) (N : ℕ) (B₀ ε R : ℝ) : Set (Distribution p.d) :=
  t18ExR5 p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν N B₀ ε R ∪ o9pcEvent p D c εc AHpc N 1 ε R

/-- **The budget of `c7r3Ex`**: five members at `pUp/240` give the record's `pUp/48`. -/
theorem c7r3Ex_real_le (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ)
    (n₁ n₂ N₁ N₂ : ℕ) (εc AHν AHpc : ℝ) (N : ℕ) (B₀ ε R pUp : ℝ)
    (hMac : (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 240)
    (hShell : (i11Law p).real (t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R) ≤ pUp / 240)
    (hChain : (i11Law p).real (t18ExChainD p D c εc AHν N ε R) ≤ pUp / 240)
    (hLo : (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) ≤ pUp / 240)
    (hPC : (i11Law p).real (o9pcEvent p D c εc AHpc N 1 ε R) ≤ pUp / 240) :
    (i11Law p).real (c7r3Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R) ≤ pUp / 48 := by
  have e : pUp / 240 = 4 * pUp / 5 / 192 := by ring
  have h5 := t18ExR5_real_le p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν N B₀ ε R (4 * pUp / 5)
    (hMac.trans e.le) (hShell.trans e.le) (hChain.trans e.le) (hLo.trans e.le)
  calc (i11Law p).real (c7r3Ex p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν AHpc N B₀ ε R)
      ≤ (i11Law p).real (t18ExR5 p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc AHν N B₀ ε R) +
        (i11Law p).real (o9pcEvent p D c εc AHpc N 1 ε R) := measureReal_union_le _ _
    _ ≤ 4 * pUp / 5 / 48 + pUp / 240 := add_le_add h5 hPC
    _ = pUp / 48 := by ring

/-! ## §7. The corrected list -/

open Classical in
/-- **O13C7, corrected** (QAUDIT-9 §K‴): `T18F4O13C7` with the corrected premise `t18PremC7pc`
(no (S); (C) per-centre in site form at `j + 2`; (E); O17's occupation event at `AHo`), the span input
on allowed subsets `T18DiscountedSpanInputC7A` (from `t18F4_o11C7pc` by `t18F4_o12C7A`), the window
premise `hwin` tied to the builder's `Hsep` (`2·t18MesoRadius R (c7Nν ε ν) + 3εR ≤ r₁R/bw^{N ε}`,
satisfiable at `N := c7N₂`, `c7r3_hwin`), the terminal term at level `j + 2` (the `4r`-box span is read
one chain level up), and the occupation constant `AHc·(1+εc)/εc + 1 ≤ AHo ≤ K.ℓp`. -/
def T18F4O13C7b (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4) (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q)) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH aO : ℝ) (K : T18C7Consts) (εc AHc AHo ν mE : ℝ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ) (hεw : ∀ ε ∈ Ioo 0 εMax₀, wm * ε ≤ 1 / 16) (hε48 : ∀ ε ∈ Ioo 0 εMax₀, 48 * ε ≤ 1) (hwin : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → 2 * t18MesoRadius R (c7Nν ε ν) + 3 * (ε * R) ≤ r₁ * R / bw ^ N ε) (hεc : 0 < εc) (hAHc : 0 ≤ AHc) (hAHo : AHc * ((1 + εc) / εc) + 1 ≤ AHo) (hAHoK : AHo ≤ K.ℓp) (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (haO : a ≤ aO) (hC : 0 < C) (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b) (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm) (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀) (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16) (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k) (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀))) (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z) (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i}) (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i) (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁) (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0) (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i)) (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b) (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b) (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i}) (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W) (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀) (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i))) (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i))) (hterm : ∀ ε ∈ Ioo 0 εMax₀, ∀ R, 0 < R → ∀ e b, ∀ i ∈ grid ε R e b,
      (εc / (1 + εc)) ^ (t18MesoLevel R (c7Nν ε ν) - (i.2.1 + 2)).toNat *
        (AUp + 2 * s18RecEta B₀ C ε) ≤ ε ^ B₀ / 2) (hharmsIn : T18HarmsInputC7 p D c K Θ) (hspanIn : T18DiscountedSpanInputC7A p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f F σ θ
      εMax₀ Θ Work G Lcap ρ Ex ν (t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν
        mE Work G AUp Cw bw r₁ n N profL v₀ wm a)) (hWork7 : ∀ ω z j, Work ω z j → t18WorkC7 p D E c aH aO K Θ ω z j) (hctr : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18PDc3cCoreBuilderFieldC7 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ f U F σ
      r k θ v₀ κ θb bA c₁ εMax₀ aD Work G Lcap ρ Ex K
      (t18PremC7pc p D E pt₁ pt₂ hpt₁ hpt₂ C B₀ M J grid k c Θ aH aO K εc AHc AHo ν mE Work G AUp Cw bw r₁
        n N profL v₀ wm a)

/-- **O12C7 on allowed subsets, as proved** (`t18F4_o12C7A`, 868edb1df): the type of the theorem. -/
def T18F4O12C7A (p : Parameters) : Prop := type_of% (@t18F4_o12C7A p)

/-- **O14C7, as proved** (`o14c7_holds`, 81ef88857): the ledger clause over event 4 at C7 for the C7
ledger core `S18LedgerLabelCoreWVC7` (restoration at `E (h + F_Z)`, O6C7r's `S18HoblC7r`). The type of
the theorem. -/
def T18F4O14C7L (p : Parameters) : Prop := type_of% (@o14c7_holds p)

/-- **Field 4's recount at C7, corrected** (QAUDIT-9 §K‴): every item of the corrected list, proved ones
included — the input of the assembly O16C7b. -/
structure T18F4RecountC7b (p : Parameters) : Prop where
  /-- O0-Prof — the D/E profile bridge (proved: `c7r_profileBridge_holds`, 3d4df7148). -/
  o0prof : T18F4ProfileBridgeC7 p
  /-- O1C7 — Lemma 13.28 at C7 (from O1's construction input: `o1c7_of_certS`, 45fd43a7b, and
  `o1certs_holds_all`, 2d5a6fb1f). -/
  o1 : T18F4O1C7 p
  /-- O1C7-X — the crossing marginals at the record's profile (proved: `c7r_crossE_of_bridge`). -/
  o1x : T18F4CrossC7E p
  /-- O3C7 — locality of `t18WorkC7` (proved: `o3c7_holds`). -/
  o3 : T18F4O3C7 p
  /-- O4 — the union lemma (proved: `t18F4_o4`). -/
  o4 : T18F4O4 p
  /-- O5C7 — the C7 harms input (proved: `o5c7_F4O5C7_holds`). -/
  o5 : T18F4O5C7 p
  /-- O6C7r — W-fb in §L1's form (proved: `o6c7r_holds`). -/
  o6 : T18F4O6C7rL p
  /-- Item 7a — `c7_untouched` (proved: `c7c_untouched_holds`). -/
  o7a : T18F4UntouchedC7 p
  /-- O9-ν — the chain bound at the mesoscopic depth (proved: `o9nu_holds`, d7c99a3cd). -/
  o9nu : T18F4O9NuC7 p
  /-- O9-PC — the per-centre chain bound (proved: `o9pc_holds`, 065326a8d); replaces O9-Pt. -/
  o9pc : T18F4O9PCC7 p
  /-- O11C7, site form (proved here: `t18F4_o11C7pc`). -/
  o11 : T18F4O11C7pc p
  /-- O11C7, event-4 form, site form (proved here: `t18F4_o11C7E4pc`). -/
  o11e4 : T18F4O11C7E4pc p
  /-- O12C7 (proved: `t18F4_o12C7`). -/
  o12 : T18F4O12C7 p
  /-- O12C7 on allowed subsets (proved: `t18F4_o12C7A`). -/
  o12A : T18F4O12C7A p
  /-- EscC7 — the escape shell's per-label probability (open; prover running). -/
  esc : T18F4EscC7 p
  /-- O13C7b — the C7 core builder, corrected (open; prover running). -/
  o13 : T18F4O13C7b p
  /-- O14C7 — the ledger clause over event 4 at C7 (proved: `o14c7_holds`). -/
  o14 : T18F4O14C7L p
  /-- O15 — `hEx`'s macro member (proved: `o15ex_o15`). -/
  o15 : T18F4O15 p
  /-- O16, first half — null-measurability of the span event (proved: `o16_spanClauseNullMeas_holds`). -/
  spanM : S18SpanClauseNullMeas p

/-- **O16C7b, the assembly** (QAUDIT-9 §K‴): from the corrected recount, the field. The intended route
is the record switched to the C7 ledger core (`S18PairPredecessorDataRPdC7b`, `T12F4RecordDataC7b`,
`s18_asm5PairPredecessorField_of_recordDataC7b` — O16's prover, in progress); the conclusion is stated
as the field so that this list does not import that uncommitted file. -/
def T18F4O16C7b (p : Parameters) : Prop :=
  0 < Q p → T18F4RecountC7b p → S01.ASM5PairPredecessorField p

/-- **Field 4's gate at C7, corrected** (QAUDIT-9 §K‴): exactly the items still open in Lean. -/
structure T18F4ObligationsC7b (p : Parameters) : Prop where
  /-- O1's construction input (`O1CertSConstructInputAll`; being split and proved, O1-CertS-Split). -/
  o1 : O1CertSConstructInputAll p
  /-- EscC7 (`T18F4EscC7`; prover running). -/
  esc : T18F4EscC7 p
  /-- O13C7b (`T18F4O13C7b`; prover running). -/
  o13 : T18F4O13C7b p
  /-- O16C7b, the assembly (`T18F4O16C7b`; prover running). -/
  o16 : T18F4O16C7b p

/-- **The corrected recount from the gate**: everything else is proved. -/
theorem T18F4ObligationsC7b.recount {p : Parameters} (h : T18F4ObligationsC7b p) :
    T18F4RecountC7b p :=
  ⟨c7r_profileBridge_holds p, o1c7_of_certS p (o1certs_holds_all p h.o1),
    c7r_crossE_of_bridge p (c7r_profileBridge_holds p), o3c7_holds p, t18F4_o4 p,
    o5c7_F4O5C7_holds p, o6c7r_holds p, c7c_untouched_holds p, o9nu_holds p, o9pc_holds p,
    t18F4_o11C7pc p, t18F4_o11C7E4pc p, t18F4_o12C7 p, @t18F4_o12C7A p, h.esc, h.o13,
    @o14c7_holds p, o15ex_o15 p, o16_spanClauseNullMeas_holds p⟩

/-- **Field 4 from its corrected C7 gate.** -/
theorem s18_asm5PairPredecessorField_of_obligationsC7b (p : Parameters) (hQ : 0 < Q p)
    (h : T18F4ObligationsC7b p) : S01.ASM5PairPredecessorField p :=
  h.o16 hQ h.recount

end PositiveQMetric

#print axioms PositiveQMetric.c7r3_chainEnv_of_site
#print axioms PositiveQMetric.c7r3_site_of_chainEnv_Ku
#print axioms PositiveQMetric.c7r3_site_of_labelEnv
#print axioms PositiveQMetric.c7r3_spanEvent_at_site
#print axioms PositiveQMetric.c7r3_premPc_of_premB
#print axioms PositiveQMetric.t18F4_o11C7pc
#print axioms PositiveQMetric.t18F4_o11C7E4pc
#print axioms PositiveQMetric.c7r3_window_cover
#print axioms PositiveQMetric.c7r3_hwin
#print axioms PositiveQMetric.c7r3Ex_real_le
#print axioms PositiveQMetric.T18F4ObligationsC7b.recount
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_obligationsC7b
