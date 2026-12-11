import PositiveQMetric.S18.T18PDbEvent
import PositiveQMetric.S15.BridgedCappedOccupation
import PositiveQMetric.S18.SiteParent

/-!
# D3a-Geometry: the label geometry at one realization (finishing plan D3a, field 4)

Target: the geometric part of `hlabCR` in `S18PairPredecessorDataRPdC` (`S18/PathInsertFieldDC.lean`),
i.e. the fields of the survivor core `S18SurvivorLabelCoreRWSPd` (`S18/PathInsertCoresD.lean`) that
describe the labels' sites, radii, lower crossings `hlow`, deep visits `hvisit`, distances to the
menu endpoints `hxfar/hyfar`, position inside `K_{0,R}` (`hlo/hhi`) and the mesoscopic span
`hspanF` that feeds the separation count `hN` — Proposition 13.31, text lines 4411–4426 (PDF p. 83):
"Intersect profile levels, span-envelope levels, and lower crossing events. The resulting inner
balls cover a fixed central portion of the original D-geodesic. Its outer visit intervals have
lengths at most `A s_i`." and "local crossing charges and occupation show that one label excludes
at most `C(ε^{νβ} + δ)/q` others".

The theorem `t18pdc3a_labelGeometry` is **deterministic, at one realization**. Its hypotheses are
* the common path: a unit-speed `K_{0,R}`-geodesic `Q` on `[0, L]` from the inner menu band
  `ρ ≤ 5R/4` to the outer menu band `ρ ≥ 7R/4` (T08-GA's menus, `t08gaPt₁/₂`), of length
  `L ≤ Lcap s_R(0)` (the cap of (13.25), R3a);
* the complement of the record's `badL = t18pdbBadL …` (T18-PDb): all-point half-density of working
  labels and Lemma 13.14's capped span event; the marginal density of the good levels;
* the record's working predicate carries the label's lower crossing at its grid site
  (`T18PDc3aWorkCrossing`; Lemma 13.2 at the label scale — a **design constraint** on the record's
  choice field `Work`, see the report);
* two further per-realization events for the record's `Ex` (D3a's own failure events):
  the macroscopic lower crossing of the shell `{11R/8 ≤ ρ ≤ 13R/8}` (`hmac`, the "common lower
  crossing quantile between these collars", text 4400–4402) and the all-point all-arm shell
  density in the band `{R ≤ ρ ≤ 2R}` at two depths (`hshell₁`, `hshell₂`; Lemma 12.9 + Lemma 2.9,
  the event of `S15.I11UniformShellDensityInput` at radius `R`).

Its conclusion: a crossing portion `[u, v] ⊆ [0, L]` of length `≥ ℓ s_R(0)` such that **every
central time** `t` of `[u, v]` is visited by a working grid label `(g, j)` (level `j` good, `j + 1`
in the window), of radius `64^{j+1}`, with
* the deep visit `ρ(Q t − g) < 64^{j+1}/2` (core field `hvisit`, `τ₀ := t`);
* the lower crossing `MiddleShellLowerCrossing A g 64^{j+1} (aH s_{64^{j+1}}(g))` (`hlow`);
* the outer visit span `≤ AH s_{64^{j+1}}(g)` of the ball `{ρ(· − g) ≤ 3·64^{j+1}}` on `[u, v]`
  (SV-18.15's interval for the heavy-bin count `heavy_bin_of_cover`, D3c);
* `R/16 < ρ(Q 0 − g)`, `R/16 < ρ(Q L − g)` and `64^{j+1} ≤ εR` (`hxfar/hyfar` once `gm ε < 1/16`);
* `R ≤ ρ(g) ≤ 2R` (`hlo/hhi` once `wm ε ≤ 3/4`);
* the mesoscopic span: the visits of `{ρ(· − g) ≤ r₀ b^{-N₂}}` by the whole path lie in one interval
  of length `≤ (C/(1+C))^{n₂} L` (Lemma 13.13 iterated to the mesoscopic scale; core field
  `hspanF` for `Hsep + gm radM ≤ r₀ b^{-N₂}`).

The central separation and clearance that Lemma 13.14's capped event needs are **proved** here from
the two events: the clearance from the band, the separation from the occupation bound at the two
crossing points `Q u`, `Q v` (`S15.constrained_nested_span_bound`).

Not covered here: the selection of a separated, coloured sub-family of these labels and the count
`hN` (the heavy-bin step, D3c), and R4-a's `harms` (the common path's arms in the class of
Definition 13.20; see the report).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-! ## Elementary facts -/

/-- The cubical radius is at most the Euclidean norm. -/
theorem t18pdc3a_cubicalRadius_le_norm {d : ℕ} (v : Space d) : cubicalRadius v ≤ ‖v‖ := by
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  exact PiLp.norm_apply_le v i

/-- The cubical distance is at most the Euclidean distance. -/
theorem t18pdc3a_cubicalRadius_sub_le_dist {d : ℕ} (a b : Space d) :
    cubicalRadius (a - b) ≤ dist a b := by
  rw [dist_eq_norm]
  exact t18pdc3a_cubicalRadius_le_norm _

/-- Reverse triangle inequality for the cubical radius about `0`. -/
theorem t18pdc3a_abs_sub_le {d : ℕ} (a b : Space d) :
    cubicalRadius (a - 0) - cubicalRadius (b - 0) ≤ cubicalRadius (a - b) := by
  have h := cubicalRadius_sub_le a b 0
  linarith

/-- Membership in the closed cube is the cubical radius bound. -/
theorem t18pdc3a_mem_cbox_iff {d : ℕ} {x z : Space d} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ HigherDimLFPP.DGZ.cbox x r ↔ cubicalRadius (z - x) ≤ r := by
  unfold cubicalRadius
  rw [pi_norm_le_iff_of_nonneg hr]
  simp only [HigherDimLFPP.DGZ.cbox, PiLp.sub_apply, Real.norm_eq_abs]
  rfl

/-- A point outside the closed cube is Euclidean-far. -/
theorem t18pdc3a_lt_dist_of_notMem_cbox {d : ℕ} {x z : Space d} {r : ℝ} (hr : 0 ≤ r)
    (h : z ∉ HigherDimLFPP.DGZ.cbox x r) : r < dist z x := by
  rw [t18pdc3a_mem_cbox_iff hr, not_le] at h
  exact h.trans_le (t18pdc3a_cubicalRadius_sub_le_dist z x)

/-- A point at cubical distance `≥ r` from the centre is outside the open cube of radius `r`. -/
theorem t18pdc3a_notMem_obox {d : ℕ} {x z : Space d} {r : ℝ} (hr : 0 < r)
    (h : r ≤ cubicalRadius (z - x)) : z ∉ HigherDimLFPP.DGZ.obox x r := by
  intro hz
  have := S15.cubicalRadius_lt_of_mem_obox hr hz
  linarith

/-- At most one level of the window has its successor outside the window (the top level). -/
theorem t18pdc3a_top_ncard_le_one {ε R : ℝ} :
    {j ∈ scaleWin ε R | j + 1 ∉ scaleWin ε R}.ncard ≤ 1 := by
  by_cases hfin : ({j ∈ scaleWin ε R | j + 1 ∉ scaleWin ε R} : Set ℤ).Finite
  swap
  · rw [Set.Infinite.ncard hfin]; exact zero_le_one
  refine (Set.ncard_le_one hfin).2 fun j₁ h₁ j₂ h₂ => ?_
  have key : ∀ j, j ∈ scaleWin ε R → j + 1 ∉ scaleWin ε R → ε * R < (64 : ℝ) ^ (j + 1) := by
    intro j hj hj1
    by_contra hle
    push Not at hle
    apply hj1
    refine ⟨le_trans hj.1 ?_, hle⟩
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := key j₁ h₁.1 h₁.2
    have h2 : (64 : ℝ) ^ (j₁ + 1) ≤ (64 : ℝ) ^ j₂ :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [h₂.1.2]
  · have h1 := key j₂ h₂.1 h₂.2
    have h2 : (64 : ℝ) ^ (j₂ + 1) ≤ (64 : ℝ) ^ j₁ :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [h₁.1.2]

/-- **The shifted counting step.** If a finite window `W` has at most one level whose successor
leaves `W`, and the labelled levels `G₁ ⊆ W` outnumber the bad levels `G₂` by more than one, then
some labelled level `j` has its successor `j + 1` in `W` and not bad. -/
theorem t18pdc3a_level_of_counts_shift {W G₁ G₂ : Set ℤ} (hW : W.Finite) (hG₁ : G₁ ⊆ W)
    (hG₂ : G₂ ⊆ W) (htop : {j ∈ W | j + 1 ∉ W}.ncard ≤ 1) (hcount : G₂.ncard + 1 < G₁.ncard) :
    ∃ j ∈ G₁, j + 1 ∈ W ∧ j + 1 ∉ G₂ := by
  by_contra hno
  push Not at hno
  have hsub : G₁ ⊆ {j ∈ W | j + 1 ∉ W} ∪ ((fun j : ℤ => j - 1) '' (G₂ ∩ W)) := by
    intro j hj
    by_cases hj1 : j + 1 ∈ W
    · refine Or.inr ⟨j + 1, ⟨hno j hj hj1, hj1⟩, by ring⟩
    · exact Or.inl ⟨hG₁ hj, hj1⟩
  have hfin1 : ({j ∈ W | j + 1 ∉ W} : Set ℤ).Finite := hW.subset fun j hj => hj.1
  have hfin2 : ((fun j : ℤ => j - 1) '' (G₂ ∩ W)).Finite := (hW.subset inter_subset_right).image _
  have h1 : G₁.ncard ≤ ({j ∈ W | j + 1 ∉ W} ∪ ((fun j : ℤ => j - 1) '' (G₂ ∩ W))).ncard :=
    Set.ncard_le_ncard hsub (hfin1.union hfin2)
  have h2 := Set.ncard_union_le ({j ∈ W | j + 1 ∉ W} : Set ℤ) ((fun j : ℤ => j - 1) '' (G₂ ∩ W))
  have h3 : ((fun j : ℤ => j - 1) '' (G₂ ∩ W)).ncard = (G₂ ∩ W).ncard :=
    Set.ncard_image_of_injective _ (fun a b hab => by simpa using hab)
  have h4 : (G₂ ∩ W).ncard ≤ G₂.ncard := Set.ncard_le_ncard inter_subset_left (hW.subset hG₂)
  omega

/-! ## Lemma 13.13 for a unit-speed constrained geodesic -/

open Classical in
/-- Success of the `k`-th nested all-arm shell `cbox w (r₀ b^{-k}) ⊆ obox w (b r₀ b^{-k})` about `w`,
with connectors in `K` (the radius-`R` version of `S15.shellGood`). -/
def t18pdc3aShellGood {d : ℕ} (A : ExtMetric (Space d)) (K : Set (Space d)) (C b r₀ : ℝ)
    (w : Space d) (k : ℕ) : Bool :=
  decide (S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox w (r₀ / b ^ k))
    (HigherDimLFPP.DGZ.obox w (b * (r₀ / b ^ k))) univ K C)

open Classical in
/-- **First-to-last visit spans of small cubes along a constrained geodesic** (Lemma 13.13's
contraction, `S15.constrained_nested_span_bound`): if at least `n` of the first `N` nested shells
about `w` succeed and both endpoints of the unit-speed `K`-geodesic `Q` on `[0, L]` are outside the
outermost shell, the visits of `cbox w (r₀ b^{-N})` span at most `(C/(1+C))^n L`. -/
theorem t18pdc3a_visitSpan_le {d : ℕ} {A : ExtMetric (Space d)} {K : Set (Space d)}
    {C b r₀ L : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀)
    (Q : ℝ → K) (hgeo : ConstrainedGeodesic A K Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L))
    (w : Space d) (N n : ℕ)
    (hn : n ≤ ((Finset.range N).filter fun k => t18pdc3aShellGood A K C b r₀ w k).card)
    (h0 : b * r₀ ≤ cubicalRadius ((Q 0 : Space d) - w))
    (hL : b * r₀ ≤ cubicalRadius ((Q L : Space d) - w)) :
    S15.visitSpan (fun t => (Q t : Space d)) L (HigherDimLFPP.DGZ.cbox w (r₀ / b ^ N)) ≤
      (C / (1 + C)) ^ n * L := by
  set P : ℝ → Space d := fun t => (Q t : Space d) with hPdef
  have hL0 : 0 ≤ L := hgeo.1.1
  have hP : A.IsCurve P 0 L := hgeo.1
  have hK : MapsTo P (Icc 0 L) K := fun t _ => (Q t).2
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u) :=
    fun u v hu huv hv => S15.len_eq_of_hasUnitSpeedOn hunit hu huv hv
  have hfin : A.internal K (Q 0, Q L) ≠ ∞ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have htime : S15.ConstrainedTimeGeodesic A K P L := by
    intro u v hu huv hv γ e f hγ hγK hγe hγf
    have hsub := constrained_geodesic_subconstraint A (le_refl _) Q hgeo hfin hu huv hv
    have hint := A.internal_le_len K hγ hγK
    have he : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : K) = Q u := Subtype.ext hγe
    have hf : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : K) = Q v := Subtype.ext hγf
    rw [he, hf, ← hsub.2] at hint
    rw [← hspd u v hu huv hv]
    exact hint
  set radius : ℕ → ℝ := fun k => r₀ / b ^ k with hrad
  have hbpos : 0 < b := by linarith
  have hradius : ∀ k, 0 ≤ radius k := fun k => div_nonneg hr₀.le (pow_pos hbpos k).le
  have hnested : ∀ k, b * radius (k + 1) ≤ radius k := fun k => by
    simp only [radius, pow_succ]
    rw [mul_div_assoc', mul_comm (b ^ k) b, mul_div_mul_left _ _ hbpos.ne']
  have hsuccess : ∀ k, t18pdc3aShellGood A K C b r₀ w k → S15.AllArmAnnulus A
      (HigherDimLFPP.DGZ.cbox w (radius k)) (HigherDimLFPP.DGZ.obox w (b * radius k)) univ K C :=
    fun k hk => of_decide_eq_true hk
  have houter : ∀ k, b * radius k ≤ b * r₀ := fun k => by
    have : radius k ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ hb.le)
    nlinarith
  have hendpoints : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox w (b * radius k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox w (b * radius k) := by
    intro k
    have hpos : 0 < b * radius k := mul_pos hbpos (div_pos hr₀ (pow_pos hbpos k))
    exact ⟨t18pdc3a_notMem_obox hpos ((houter k).trans h0),
      t18pdc3a_notMem_obox hpos ((houter k).trans hL)⟩
  have hspan := S15.constrained_nested_span_bound hC hb.le w radius hradius hnested
    (t18pdc3aShellGood A K C b r₀ w) hsuccess hP hcont hK hspd htime hendpoints N
  have hq0 : 0 ≤ C / (1 + C) := div_nonneg hC (by linarith)
  have hq1 : C / (1 + C) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpow := pow_le_pow_of_le_one hq0 hq1 hn
  exact hspan.trans (mul_le_mul_of_nonneg_right hpow hL0)

/-- A visit-span bound in the form of the core's `hspanF`: all visits of `K` by `P` during
`[0, L]` lie in one window `[t₁, t₂]` of length `≤ B`. -/
theorem t18pdc3a_window_of_visitSpan {d : ℕ} {P : ℝ → Space d} {L B : ℝ} {K : Set (Space d)}
    (h : S15.visitSpan P L K ≤ B) :
    ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ B ∧ ∀ τ ∈ Icc 0 L, P τ ∈ K → τ ∈ Icc t₁ t₂ := by
  classical
  by_cases hne : (S15.visitTimes P L K).Nonempty
  · have hspan : S15.visitSpan P L K =
        sSup (S15.visitTimes P L K) - sInf (S15.visitTimes P L K) := by
      simp only [S15.visitSpan, hne, ↓reduceIte]
    refine ⟨sInf (S15.visitTimes P L K), sSup (S15.visitTimes P L K),
      csInf_le_csSup hne (S15.visitTimes_bddBelow P L K) (S15.visitTimes_bddAbove P L K),
      by linarith, fun τ hτ hK => ⟨csInf_le (S15.visitTimes_bddBelow P L K) ⟨hτ, hK⟩,
        le_csSup (S15.visitTimes_bddAbove P L K) ⟨hτ, hK⟩⟩⟩
  · refine ⟨0, 0, le_rfl, by linarith [S15.visitSpan_nonneg P L K], fun τ hτ hK => ?_⟩
    exact absurd ⟨τ, hτ, hK⟩ hne

/-! ## The label geometry at one realization -/

/-- **What D3a needs of the record's working events** (design constraint on the choice field
`Work`): a working label `(z, j)` names a grid site `gOf j z` within `64^j/2` of `z` that carries
Lemma 13.2's middle-shell lower crossing at the next scale `64^{j+1}`, in the unit of that scale.
(D2's `t18wlWork` alone does not contain a crossing; see the report.) -/
def T18PDc3aWorkCrossing {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (aH : ℝ) : Prop :=
  ∀ z j, Work z j → cubicalRadius (z - gOf j z) ≤ (64 : ℝ) ^ j / 2 ∧
    MiddleShellLowerCrossing A (gOf j z) ((64 : ℝ) ^ (j + 1)) (aH * s ((64 : ℝ) ^ (j + 1)) (gOf j z))

/-- **One label of the D3a geometry** at time `t` of the path `P` on `[0, L]` with crossing portion
`[u, v]`: level `j` good and working, with `j + 1` in the window; the grid site `g` of a working
label `(z, j)` is visited at `t` within half the label radius `64^{j+1}` (`hvisit`); it carries the
lower crossing at the label radius in the label's unit (`hlow`); visits of its `3·64^{j+1}`-ball
during `[u, v]` span `≤ AH s_{64^{j+1}}(g)` (Lemma 13.14); `g` is `R/16`-far from both endpoints
and lies in `R ≤ |g|_∞ ≤ 2R`; and the visits of the mesoscopic cube `cbox g (r₀ b^{-N})` during
`[0, L]` lie in a window of length `≤ (C/(1+C))^n L` (Lemma 13.13; the core's `hspanF`). -/
def T18PDc3aLabelAt {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (G : Set ℤ)
    (aH AH ε R C b r₀ : ℝ) (N n : ℕ) (P : ℝ → Space d) (L u v t : ℝ) (j : ℤ) (g : Space d) :
    Prop :=
  (j ∈ scaleWin ε R ∩ G ∧ j + 1 ∈ scaleWin ε R ∧ ∃ z, Work z j ∧ gOf j z = g) ∧
  cubicalRadius (P t - g) < (64 : ℝ) ^ (j + 1) / 2 ∧
  MiddleShellLowerCrossing A g ((64 : ℝ) ^ (j + 1)) (aH * s ((64 : ℝ) ^ (j + 1)) g) ∧
  (∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, cubicalRadius (P t₁ - g) ≤ 3 * (64 : ℝ) ^ (j + 1) →
    cubicalRadius (P t₂ - g) ≤ 3 * (64 : ℝ) ^ (j + 1) →
    t₂ - t₁ ≤ AH * s ((64 : ℝ) ^ (j + 1)) g) ∧
  R / 16 < cubicalRadius (P 0 - g) ∧ R / 16 < cubicalRadius (P L - g) ∧
  R ≤ cubicalRadius g ∧ cubicalRadius g ≤ 2 * R ∧
  ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ (C / (1 + C)) ^ n * L ∧
    ∀ τ ∈ Icc 0 L, cubicalRadius (P τ - g) ≤ r₀ / b ^ N → τ ∈ Icc t₁ t₂

open Classical in
/-- **D3a: the label geometry at one realization** (Prop. 13.31's labels along a menu geodesic;
SV-18.14). Deterministic. Let `Q` be a unit-speed `K_{0,R}`-geodesic on `[0, L]`, `L ≤ Lcap s_R`,
from the inner band `|Q 0|_∞ ≤ 5R/4` to the outer band `|Q L|_∞ ≥ 7R/4` (T08-GA's menus). Assume,
at this realization: the complement of `badL` (`hdens`, `hhalf`, `hspan`); the working events
carry crossings at grid sites (`hWork`); the macroscopic shell crossing `11R/8 → 13R/8` costs
`≥ ℓ s_R` (`hmac`); and at every point of `R ≤ |w|_∞ ≤ 2R` at least `n₁` of the first `N₁`, and
`n₂` of the first `N₂`, nested all-arm shells succeed (`hshell₁`, `hshell₂`; Lemma 13.12 at all
points, scaled to radius `R`). Then the crossing portion `[u, v]` (last exit from `11R/8` before
the first hit of `13R/8`) has length `≥ ℓ s_R`, stays in `11R/8 ≤ |·|_∞ ≤ 13R/8`, and at every
central time of `[u, v]` there is a label `T18PDc3aLabelAt`: site, radius, `hvisit`, `hlow`, span
envelope, clearance and the mesoscopic window `hspanF`. -/
theorem t18pdc3a_labelGeometry {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (G : Set ℤ)
    {aH AH Lcap ρ ε R sR ℓ C b r₀ L : ℝ} {N₁ n₁ N₂ n₂ : ℕ}
    (hR : 0 < R) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hsR : 0 < sR)
    (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀) (hbr₀ : b * r₀ ≤ R / 16)
    (hρ98 : ρ ≤ 9 / 8) (hρsep : ρ * R ≤ r₀ / b ^ N₁)
    (hocc : (C / (1 + C)) ^ n₁ * Lcap < ℓ / 4)
    (hW16 : 16 ≤ (scaleWin ε R).ncard)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L))
    (hx : cubicalRadius (Q 0 : Space d) ≤ 5 * R / 4)
    (hy : 7 * R / 4 ≤ cubicalRadius (Q L : Space d))
    (hcap : L ≤ Lcap * sR)
    (hdens : T18PDbMarginalDenseAt G ε R) (hhalf : T18PDbWorkingHalfDensity Work G ε R)
    (hspan : CappedSpanEvent A s AH Lcap ρ R ε sR)
    (hWork : T18PDc3aWorkCrossing A s Work gOf aH)
    (hmac : ∀ a c : Space d, cubicalRadius a = 11 * R / 8 → cubicalRadius c = 13 * R / 8 →
      ENNReal.ofReal (ℓ * sR) ≤ A (a, c))
    (hshell₁ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ w k).card)
    (hshell₂ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₂ ≤ ((Finset.range N₂).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ w k).card) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ L ∧ ℓ * sR ≤ v - u ∧
      (∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (Q τ : Space d) ∧
        cubicalRadius (Q τ : Space d) ≤ 13 * R / 8) ∧
      ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space d,
        T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N₂ n₂ (fun τ => (Q τ : Space d)) L u v t
          j g := by
  set P : ℝ → Space d := fun τ => (Q τ : Space d) with hPdef
  have hL0 : 0 ≤ L := hgeo.1.1
  have hcr : ∀ x : Space d, cubicalRadius (x - 0) = cubicalRadius x := fun x => by rw [sub_zero]
  have hrev : ∀ a c : Space d, cubicalRadius a - cubicalRadius c ≤ cubicalRadius (a - c) :=
    fun a c => by have := t18pdc3a_abs_sub_le a c; rwa [hcr, hcr] at this
  have hrev' : ∀ a c : Space d, cubicalRadius c - cubicalRadius a ≤ cubicalRadius (a - c) :=
    fun a c => by
      have := hrev c a
      have hs : cubicalRadius (c - a) = cubicalRadius (a - c) := by
        unfold cubicalRadius
        rw [show (fun i : Fin d => (c - a) i) = -(fun i : Fin d => (a - c) i) by
          funext i; simp, norm_neg]
      linarith
  -- the crossing portion `[u, v]`
  have hfc : ContinuousOn (fun τ => cubicalRadius (P τ)) (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn hcont
  obtain ⟨v, hvI, hv0, hvval, hvbelow⟩ := exists_first_ge hfc
    (show cubicalRadius (P 0) < 13 * R / 8 by simp only [P]; linarith)
    ⟨L, right_mem_Icc.mpr hL0, by simp only [P]; linarith⟩
  have hfc' : ContinuousOn (fun τ => cubicalRadius (P τ)) (Icc 0 v) :=
    hfc.mono (Icc_subset_Icc le_rfl hvI.2)
  obtain ⟨u, huI, huv, huval, huabove⟩ := exists_last_le hfc' hvI.1
    (show cubicalRadius (P 0) ≤ 11 * R / 8 by simp only [P]; linarith)
    (show 11 * R / 8 < cubicalRadius (P v) by rw [hvval]; linarith)
  have hband : ∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧
      cubicalRadius (P τ) ≤ 13 * R / 8 := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h, huval]
      · exact (huabove τ ⟨h, hτ.2⟩).le
    · rcases eq_or_lt_of_le hτ.2 with h | h
      · rw [h, hvval]
      · exact (hvbelow τ ⟨huI.1.trans hτ.1, h⟩).le
  -- length of the crossing portion
  have hlen : ℓ * sR ≤ v - u := by
    have h1 := hmac (P u) (P v) huval hvval
    have h2 := A.le_len P huv.le
    have h3 : A.len P u v = ENNReal.ofReal (v - u) :=
      S15.len_eq_of_hasUnitSpeedOn hunit huI.1 huv.le hvI.2
    rw [h3] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (h1.trans h2)
  refine ⟨u, v, huI.1, huv, hvI.2, hlen, hband, ?_⟩
  intro t ht
  have hvu : 0 < v - u := by linarith
  have htI : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htL : t ∈ Icc 0 L := ⟨huI.1.trans htI.1, htI.2.trans hvI.2⟩
  have huL : u ∈ Icc 0 L := ⟨huI.1, huv.le.trans hvI.2⟩
  have hvL : v ∈ Icc 0 L := ⟨huI.1.trans huv.le, hvI.2⟩
  have hbpos : 0 < b := by linarith
  -- central separation from `Q u` and `Q v` (Lemma 13.13 at the two ends)
  have hq0 : 0 ≤ (C / (1 + C)) ^ n₁ := pow_nonneg (div_nonneg hC (by linarith)) _
  have hoccL : (C / (1 + C)) ^ n₁ * L < (v - u) / 4 := by
    have h1 : (C / (1 + C)) ^ n₁ * L ≤ (C / (1 + C)) ^ n₁ * Lcap * sR := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcap hq0
    have h2 : (C / (1 + C)) ^ n₁ * Lcap * sR < ℓ / 4 * sR := mul_lt_mul_of_pos_right hocc hsR
    nlinarith
  have hrN : 0 ≤ r₀ / b ^ N₁ := div_nonneg hr₀.le (pow_pos hbpos _).le
  have hsep : ∀ w ∈ ({u, v} : Set ℝ), ρ * R ≤ dist (Q t : Space d) (Q w : Space d) := by
    intro w hw
    have hwL : w ∈ Icc 0 L := by rcases hw with rfl | rfl; exacts [huL, hvL]
    have hwb := hband w (by rcases hw with rfl | rfl; exacts [⟨le_rfl, huv.le⟩, ⟨huv.le, le_rfl⟩])
    have hfar : (v - u) / 4 ≤ |t - w| := by
      rcases hw with rfl | rfl
      · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
      · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont (P w) N₁ n₁
      (hshell₁ (P w) (by linarith [hwb.1]) (by linarith [hwb.2]))
      (by
        have h1 : cubicalRadius (P w) - cubicalRadius (P 0) ≤ cubicalRadius (P 0 - P w) :=
          hrev' _ _
        have h2 : cubicalRadius (P 0) ≤ 5 * R / 4 := hx
        exact le_trans (by linarith [hwb.1]) h1)
      (by
        have h1 : cubicalRadius (P L) - cubicalRadius (P w) ≤ cubicalRadius (P L - P w) :=
          hrev _ _
        have h2 : 7 * R / 4 ≤ cubicalRadius (P L) := hy
        exact le_trans (by linarith [hwb.2]) h1)
    have hnot : (Q t : Space d) ∉ HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁) := by
      intro hin
      have hwin : P w ∈ HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁) := by
        rw [t18pdc3a_mem_cbox_iff hrN, sub_self]
        exact (t18pdc3a_cubicalRadius_le_norm 0).trans (by rw [norm_zero]; exact hrN)
      have hv1 : w ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) :=
        ⟨hwL, hwin⟩
      have hv2 : t ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) :=
        ⟨htL, hin⟩
      have e1 := S15.sub_le_visitSpan hv1 hv2
      have e2 := S15.sub_le_visitSpan hv2 hv1
      have : |t - w| ≤ S15.visitSpan P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) := by
        rcases le_total w t with h | h
        · rw [abs_of_nonneg (by linarith)]; exact e1
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hpow : (C / (1 + C)) ^ n₁ * L < (v - u) / 4 := hoccL
      linarith
    exact hρsep.trans (t18pdc3a_lt_dist_of_notMem_cbox hrN hnot).le
  -- clearance of the crossing portion
  have hclear : ∀ τ ∈ Icc u v, ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q τ : Space d) y := by
    intro τ hτ y hy
    have hb' := hband τ hτ
    have hd := t18pdc3a_cubicalRadius_sub_le_dist (Q τ : Space d) y
    simp only [cappedConstraint, Set.mem_ofPred_eq, hcr, not_and_or, not_le] at hy
    have h98 : ρ * R ≤ 9 / 8 * R := mul_le_mul_of_nonneg_right hρ98 hR.le
    rcases hy with hy | hy
    · have := hrev (Q τ : Space d) y; simp only [P] at hb'; linarith
    · have := hrev' (Q τ : Space d) y; simp only [P] at hb'; linarith
  -- the capped span event on the shifted sub-geodesic `[u, v]`
  have hfin : A.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L) ≠ ⊤ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q u v :=
    constrained_geodesic_subconstraint A (subset_refl _) Q hgeo hfin huI.1 huv.le hvI.2
  have hshift := constrainedGeodesic_shift A _ hsub
  have huvI : Icc u v ⊆ Icc 0 L := Icc_subset_Icc huI.1 hvI.2
  have hunit' : HasUnitSpeedOn (A.pt ∘ fun τ => (Q (τ + u) : Space d)) (Icc 0 (v - u)) := by
    have hu : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc (0 + u) (v - u + u)) := by
      rw [zero_add, sub_add_cancel]
      exact hasUnitSpeedOn_restrict hunit huvI (fun _ _ => rfl)
    exact hasUnitSpeedOn_comp_add hu
  have hmaps : ∀ τ ∈ Icc 0 (v - u), τ + u ∈ Icc u v :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclear' : ∀ τ ∈ Icc 0 (v - u), ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q (τ + u) : Space d) y :=
    fun τ hτ y hy => hclear _ (hmaps τ hτ) y hy
  have ht' : t - u ∈ Icc ((v - u) / 4) (3 * (v - u) / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : t - u + u = t := by ring
  have e2 : (0 : ℝ) + u = u := by ring
  have e3 : v - u + u = v := by ring
  have hsep0' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (0 + u) : Space d) := by
    rw [e1, e2]; exact hsep u (by simp)
  have hsepL' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (v - u + u) : Space d) := by
    rw [e1, e3]; exact hsep v (by simp)
  have hcap' : v - u ≤ Lcap * sR := by linarith [huI.1, hvI.2]
  have hS := hspan (v - u) (fun τ => Q (τ + u)) hshift hunit' hcap' hclear' (t - u) ht' hsep0'
    hsepL'
  simp only [e1] at hS
  -- the half-density of working labels at `Q t`
  have hloc := hhalf _ (Q t).2
  -- counting: a working level `j` with `j + 1` span-good
  set W := scaleWin ε R with hWdef
  have hWfin : W.Finite := s4c_scaleWin_finite hε hR
  set G₁ : Set ℤ := {j ∈ W ∩ G | ∃ z : Space d,
    cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ Work z j} with hG₁
  set G₂ : Set ℤ := {j ∈ W | ¬ SpanGood s AH (fun τ => (Q (τ + u) : Space d)) (v - u)
    (Q t : Space d) ((64 : ℝ) ^ j)} with hG₂
  have hWG : (W.ncard : ℝ) < 4 * ((W ∩ G).ncard : ℝ) := by
    have := hdens; unfold T18PDbMarginalDenseAt at this; linarith
  have hWG' : W.ncard < 4 * (W ∩ G).ncard := by exact_mod_cast hWG
  have hcount : G₂.ncard + 1 < G₁.ncard := by
    have h1 : 16 * G₂.ncard ≤ W.ncard := hS
    have h2 : (W ∩ G).ncard ≤ 2 * G₁.ncard := hloc
    omega
  obtain ⟨j, hj₁, hjW, hj₂⟩ := t18pdc3a_level_of_counts_shift hWfin
    (fun j hj => hj.1.1) (fun j hj => hj.1) (t18pdc3a_top_ncard_le_one) hcount
  obtain ⟨hjWG, z, hz, hw⟩ := hj₁
  have hgood : SpanGood s AH (fun τ => (Q (τ + u) : Space d)) (v - u) (Q t : Space d)
      ((64 : ℝ) ^ (j + 1)) := by
    by_contra hc; exact hj₂ ⟨hjW, hc⟩
  obtain ⟨hzg, hlow⟩ := hWork z j hw
  set g := gOf j z with hgdef
  -- scale bookkeeping
  have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hj0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hjε : (64 : ℝ) ^ (j + 1) ≤ ε * R := hjW.2
  have hεR : ε * R ≤ R / 8 := by nlinarith
  have htg : cubicalRadius ((Q t : Space d) - g) < (64 : ℝ) ^ (j + 1) / 2 := by
    have := cubicalRadius_sub_le (Q t : Space d) z g
    rw [h64]; linarith
  have htg' : cubicalRadius ((Q t : Space d) - g) < R / 16 := by linarith
  have htb := hband t htI
  have hg1 : 21 * R / 16 < cubicalRadius g := by
    have := hrev (Q t : Space d) g; simp only [P] at htb; linarith
  have hg2 : cubicalRadius g < 27 * R / 16 := by
    have := hrev' (Q t : Space d) g; simp only [P] at htb; linarith
  have hg0 : R / 16 < cubicalRadius ((Q 0 : Space d) - g) := by
    have := hrev' (Q 0 : Space d) g; linarith
  have hgL : R / 16 < cubicalRadius ((Q L : Space d) - g) := by
    have := hrev (Q L : Space d) g; linarith
  refine ⟨j, g, ⟨hjWG, hjW, z, hw, rfl⟩, htg, hlow, ?_, hg0, hgL, by linarith, by linarith, ?_⟩
  · -- Lemma 13.14's span envelope at the label, on `[u, v]`
    intro t₁ h₁ t₂ h₂ hv₁ hv₂
    have h₁' : t₁ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    have h₂' : t₂ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have f₁ : t₁ - u + u = t₁ := by ring
    have f₂ : t₂ - u + u = t₂ := by ring
    have hv₁' : cubicalRadius ((Q (t₁ - u + u) : Space d) - g) ≤ 3 * (64 : ℝ) ^ (j + 1) := by
      rw [f₁]; exact hv₁
    have hv₂' : cubicalRadius ((Q (t₂ - u + u) : Space d) - g) ≤ 3 * (64 : ℝ) ^ (j + 1) := by
      rw [f₂]; exact hv₂
    have := hgood g htg (t₁ - u) h₁' (t₂ - u) h₂' hv₁' hv₂'
    linarith
  · -- Lemma 13.13's mesoscopic window at the label
    have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont g N₂ n₂
      (hshell₂ g (by linarith) (by linarith)) (by linarith) (by linarith)
    obtain ⟨t₁, t₂, h12, hlen12, hwin⟩ := t18pdc3a_window_of_visitSpan hsp
    refine ⟨t₁, t₂, h12, hlen12, fun τ hτ hτg => hwin τ hτ ?_⟩
    exact (t18pdc3a_mem_cbox_iff (div_nonneg hr₀.le (pow_pos hbpos _).le)).2 hτg

end PositiveQMetric

#print axioms PositiveQMetric.t18pdc3a_level_of_counts_shift
#print axioms PositiveQMetric.t18pdc3a_visitSpan_le
#print axioms PositiveQMetric.t18pdc3a_window_of_visitSpan
#print axioms PositiveQMetric.t18pdc3a_labelGeometry
