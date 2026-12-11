import PositiveQMetric.S18.O1PlacedAmp
import PositiveQMetric.S18.O1Real

/-!
# O1-Placed: the placed-template restoration from the construction on the marks event

**Target** (`o1RealPlacedInput_holds`): O1-Real's named hypothesis `O1RealPlacedInput` (Lemma 13.28's
restoration for placed smooth unit templates with the constants pinned), for the canonical pair under
`0 < Q p`.

**What the target asks, and what the paper proves.** `O1RealPlacedInput` is T18-TA's per-trial form:
ONE relaxed reverse witness at ONE trial centre `x` (radius `64^j`) must give the label's working
event (radius `64^{j+σ}`) except with probability `η`. The paper's construction never runs from one
witness: the protected star of Lemma 13.17 has one protected middle per leaf ("every route from `pᵢ`
to the central part crosses its protected middle"), and Proposition 13.19's inactive restoration
needs it ("an inactive excursion through the body uses only one leaf gate", text 3672): an
excursion between two leaf gates that crosses no protected middle has neither an active shortcut
nor a cheap deletion. Lemma 13.28 therefore amplifies first: "Every prescribed interior box therefore
contains a protected mark with the desired high probability" (text 4139–4140), and then runs the
construction on that event (4144–4167).

**Route (proved here and in `O1PlacedAmp.lean`).**
1. The trial witness at `x` is not needed: `P(RW_x ∩ ¬Work) ≤ P(¬Work)`.
2. Amplification (`o1p_outer_marks`, proved with no hypothesis): at capped good levels, natural
   protected marks are abundant — outside probability `η/2`, every prescribed box (fixed in label units)
   contains a trial centre carrying the relaxed reverse witness at the trial radius `64^j`, for all large
   `σ`. This is T18-TA's argument with `m` boxes and no restoration step (D1-R4's fine transfer, the
   white-noise split, independence of fine blocks, translation invariance of the capped event).
3. The ONE named hypothesis `O1PlacedBoxInput` is the paper's construction on the marks event:
   constants pinned to `P` and `g` (only `b'`, `rG` free), finitely many smooth unit templates per `σ`
   satisfying the unit contract, finitely many boxes (centres `uᵢ`, common radius `θb > 0`, in label
   units), and for `σ ≥ σR`: marks in all boxes without the working event of any placed template has
   probability `≤ η`. Its content is Proposition 13.19 with strict reserves and Lemmas 13.21–13.27 run
   on the marks (protected star through the marks, ports, wall certificate, countable family,
   finite prefix over the levels).
4. Measurability of the placed working event (D1-R4's `t18d1r4_nullMeasurable_work`, with the
   placement contract `t18o1_place_ctr`) lets step 2 apply (`o1p_marginal_of_boxRestore`).

**Transfer to C6.** The generic step (`o1p_restorationAt_of_boxRestore`) is stated for an arbitrary
null-measurable working event and uses no label constant (`ρc`, the band, `wm` do not occur): C6's
`t18WorkC6` gets the same reduction verbatim. The C5 corollaries carry the constants as the record
`O1RealPre` with its explicit inequalities (`h_band`, `h_mod`, `h_clk`, `h_span`, `h_wm`, …).

**Probes** (§4): the static clauses are satisfiable for every input (`o1placed_static_inhabited`); the
hypothesis implies the marginal bound `P(¬Work) ≤ 2η` at every centre (`o1placed_marginal`), so it
cannot hold through an empty marks event; and the marginal bound implies it for any boxes
(`o1placed_box_of_marginal`), so it is no stronger than "some template of a finite family restores
with high probability" — the content of Lemma 13.28. Conversely O1-Real's per-trial hypothesis at a
single small `η` gives the box hypothesis (`o1placed_box_of_realPlaced`, via the single-`η`
amplification `o1p_marginal_of_trialRestore`), so the two "for all inputs" forms are equivalent
(`o1placed_inputAll_iff`): the reduction loses nothing.

**Contract risk for whoever proves the hypothesis (F-hbuff, sharpened).** S17's deletion cost is the
internal `E`-distance inside the deletion's buffer (`restorationEndpointCost`), and the contract asks
`f ≤ 0` on every buffer (`hbuff`). So no replacement route may enter `{f > 0}`: Proposition 13.19's
inactive replacement along the discounted leaf stub (cost `2δ + len Kᵢ`, text 3674–3677) and its
general replacement "through the full tree" (3678–3680) are not admissible as written. Route: discount
only the central tree strictly inside the inner body (`supp χ ⊆ L_in`), keep the leaf stubs and leaf
holes at weight `1` (insertion pays `Σ len Kᵢ ≪ a`), take the gate buffers to be neighbourhoods of
stubs, holes and access annuli disjoint from `tsupport f`, and record for the general bound one route
between the gates in the complement of `tsupport f` (finite cost; `rG` is chosen after the finite
prefix, 4164–4166).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The generic reduction (any null-measurable working event; C6-proof) -/

/-- **Box restoration gives restoration from any trial witness** (generic in the working event):
if `Work` is null-measurable and fails on the marks event with probability `≤ η/2` for all large
shifts, then for all large shifts, every capped good level, every label centre `z` and **every** set
of trial events `RW` and trial centre `x`, `P(RW b₂ x j ∩ ¬Work) ≤ η` (in particular in T18-TA's
per-trial form, `T18TARestorationOn` at `{b₂}`, for every admission factor). -/
theorem o1p_restorationAt_of_boxRestore (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b₂ : ℝ)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    {m : ℕ} (cen : Fin m → Space p.d → ℤ → Space p.d) {θb : ℝ} (hθb : 0 < θb)
    {η : ℝ} (hη : 0 < η) (σR : ℤ)
    (H : ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1pMarks p D E c ARev ρ b₂ cen θb σ z j ∩ {h | ¬ Work σ h z (j + σ)}) ≤
        ENNReal.ofReal (η / 2))
    (RW : ℝ → Space p.d → ℤ → Set (Distribution p.d)) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z x : Space p.d, i11Law p (RW b₂ x j ∩ {h | ¬ Work σ h z (j + σ)}) ≤ ENNReal.ofReal η := by
  obtain ⟨σ₀, hσ₀⟩ := o1p_marginal_of_boxRestore p hD hE hDpre hEpre hBD hBE c hp hp1 hρ0 hρ1 b₂
    Work hWork cen hθb (half_pos hη) σR H
  refine ⟨σ₀, fun σ hσ j hj z x => ?_⟩
  refine (measure_mono inter_subset_right).trans ?_
  have := hσ₀ σ hσ j hj z
  rwa [show 2 * (η / 2) = η by ring] at this

/-! ## §2. The named hypothesis: Lemma 13.28's construction on the marks event (C5 form) -/

/-- The box centres in absolute coordinates for the shifted label `(z + v J, 64^J)` and box centres
`u i` in label units. -/
def o1placedCen {d : ℕ} {m : ℕ} (v : ℤ → Space d) (u : Fin m → Space d) :
    Fin m → Space d → ℤ → Space d :=
  fun i z J => z + v J + (64 : ℝ) ^ J • u i

/-- **The one named hypothesis of O1-Placed: Lemma 13.28's construction on the marks event**, with
the constants pinned (O1-Real's `O1RealAgreeL K P g`: only the threshold `b'` and the general
restoration bound `rG` are free). There are an admission factor `θa`, an inner shift `v` (trial
centres strictly inside the band), a strict reserve `ρ' ∈ (0,1)`, for every shift `σ` a **finite**
family `T σ` of **smooth** unit templates satisfying the unit contract `T18O1TemplateOK K`, a threshold
`σR`, and finitely many boxes (centres `u i` and one radius `θb > 0`, in label units), such that for
every `σ ≥ σR`, every capped good level `j` of `b₂` and every centre `z`: a protected mark in every box
(`o1pMarks`: in box `i` some trial centre carries the relaxed reverse witness at radius `64^j`) without
the working event of any template of `T σ` placed at the label `(z + v(j+σ), 64^{j+σ})` has
probability `≤ η`.

Paper content: Lemma 13.28's proof after the amplification (text 4144–4167): the common
inverse-modulus, occupation and annular event; the compact arm classes of the given constants
(Lemma 13.21); the protected star through the marks (Lemmas 13.15–13.17) with the ports of
Lemma 13.23; Proposition 13.19 with strict reserves, recorded as a wall certificate (Definition 13.24,
order (13.18)–(13.21)), keeping the positive part of the profile off the buffers where the contract asks
`f ≤ 0` (O1-Real's F-hbuff); certificate sufficiency and persistence (Lemmas 13.22, 13.25); the
countable smooth family and measurable working events (Lemma 13.26); the finite prefix over the levels
(Lemma 13.27). -/
def O1PlacedBoxInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (P : O1RealPre) (g : ℝ) : Prop :=
  ∃ (K : T18O1C5Consts) (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d)
      (σR : ℤ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ),
    O1RealAgreeL K P g ∧ 0 < θa ∧ P.a_f + θa < r₀ ∧ r₀ + θa < P.b_f ∧
    (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
    (∀ σ, (range (T σ)).Finite) ∧
    (∀ σ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(T σ k).f) ∧
    (∀ σ k, T18O1TemplateOK K (T σ k)) ∧ 0 < θb ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
        {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (t18o1Place p.ξ.1 c c₁ K (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))}) ≤
        ENNReal.ofReal η

/-- The named hypothesis under the target's hypotheses (the same binder list as O1-Real's
`O1RealInputAll`). -/
def O1PlacedBoxInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
    ∀ (P : O1RealPre), Real.sqrt p.d * P.b_f < 1 → ∀ (g : ℝ), 0 < g → ∀ η : ℝ, 0 < η →
      O1PlacedBoxInput p D E c c₁ ARev pRev b₂ η P g

/-! ## §3. The target from the named hypothesis -/

/-- The working event of a placed template family at the shifted labels (R4-a's `t18pdc3bWork` for
the data `t18o1Place … (T σ k) z' (64^{J'})`, read at the label centre `z + v J`). -/
def o1placedWork (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18O1C5Consts)
    (T : ℤ → ℕ → T18O1Template p.d) (v : ℤ → Space p.d) :
    ℤ → Distribution p.d → Space p.d → ℤ → Prop :=
  fun σ h z J => t18pdc3bWork p D E
    (fun z' J' k => t18o1Place p.ξ.1 c c₁ K (T σ k) z' ((64 : ℝ) ^ J')) h (z + v J) J

/-- **The placed working event is null-measurable** (D1-R4's `t18d1r4_nullMeasurable_work`; the
placed data satisfy the contract, `t18o1_place_ctr`, hence are admissible). -/
theorem o1placed_nullMeasurable_work (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (c₁ : ℝ) (K : T18O1C5Consts) (T : ℤ → ℕ → T18O1Template p.d)
    (hT : ∀ σ k, T18O1TemplateOK K (T σ k)) (v : ℤ → Space p.d) (σ : ℤ) (z : Space p.d) (J : ℤ) :
    NullMeasurableSet {h | o1placedWork p D E c c₁ K T v σ h z J} (i11Law p) := by
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
  have hr : ∀ J : ℤ, 0 < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
    (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2)
    (fun z' J' k => t18o1Place p.ξ.1 c c₁ K (T σ k) z' ((64 : ℝ) ^ J'))
    (fun z' J' k => (t18o1_place_ctr p.ξ.1 c c₁ K (T σ k) (hT σ k) z' (hr J')).adm)
    (fun z' J' k => (t18o1_place_ctr p.ξ.1 c c₁ K (T σ k) (hT σ k) z' (hr J')).armAdm)
    (z + v J) J

/-- **O1-Placed's target: O1-Real's placed-template restoration**, CONDITIONAL on the construction on
the marks event (`O1PlacedBoxInput` at `η/2`). The data (constants, admission factor, inner shift,
reserve, templates) are the hypothesis's; only the microscopic threshold changes (it also absorbs the
amplification, `o1p_outer_marks`). The trial witness at `x` is not used. -/
theorem o1RealPlacedInput_holds (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (c₁ ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1) (b₂ : ℝ) {η : ℝ}
    (hη : 0 < η) (P : O1RealPre) (g : ℝ)
    (H : O1PlacedBoxInput p D E c c₁ ARev pRev b₂ (η / 2) P g) :
    O1RealPlacedInput p D E c c₁ ARev pRev b₂ η P g := by
  obtain ⟨K, θa, r₀, ρ', v, T, σR, m, u, θb, hK, hθa, hlo, hhi, hv, hρ0, hρ1, hfin, hsm, hT, hθb,
    hR⟩ := H
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨σ₀, hσ₀⟩ := o1p_restorationAt_of_boxRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hρ0 hρ1 b₂ (o1placedWork p D E c c₁ K T v)
    (o1placed_nullMeasurable_work p hQ hD hDpre hE hEpre c c₁ K T hT v)
    (o1placedCen v u) hθb hη σR hR (T18D1R4DistRW p D E c ARev ρ')
  exact ⟨K, θa, r₀, ρ', v, T, σ₀, hK, hθa, hlo, hhi, hv, hρ0, hρ1, hfin, hsm, hT,
    fun σ hσ j hj z x _ => hσ₀ σ hσ j hj z x⟩

/-- **O1-Placed under the target's hypotheses**: the named hypothesis for every admissible input gives
O1-Real's `O1RealInputAll` (the hypothesis is used at `η/2`). -/
theorem o1placed_inputAll (p : Parameters) (H : O1PlacedBoxInputAll p) : O1RealInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg η hη
  exact o1RealPlacedInput_holds p hQ hD hDpre hE hEpre c c₁ ARev pRev hp0 hp1 b₂ hη P g
    (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg (η / 2) (half_pos hη))

/-- **Lemma 13.28 with the arm constants fixed first (O1-Real's target), CONDITIONAL on
`O1PlacedBoxInputAll`** (`t18_lemma1328_fixedArms` composed with `o1placed_inputAll`). -/
theorem t18_lemma1328_fixedArms_of_box (p : Parameters) (H : O1PlacedBoxInputAll p) :
    O1RealTarget p :=
  t18_lemma1328_fixedArms p (o1placed_inputAll p H)

/-- **The gate's O1 (with `1 < c₁ b₂` and `√d · b_f < 1`), CONDITIONAL on `O1PlacedBoxInputAll`**. -/
theorem o1placed_T18F4O1GR (p : Parameters) (H : O1PlacedBoxInputAll p) : T18F4O1GR p :=
  o1real_T18F4O1GR p (t18_lemma1328_fixedArms_of_box p H)

/-! ## §4. Probes -/

/-- **Probe 1 (static clauses satisfiable).** Every clause of `O1PlacedBoxInput` except the
probability bound holds for every fixed constants `P`, charge `g > 0` and number of boxes `m`
(the zero template family of O1-Real's `o1real_static_inhabited`, boxes of radius `1` centred at the
label's trial centre `z + v J`). The content of the hypothesis is the probability bound alone. -/
theorem o1placed_static_inhabited (p : Parameters) (P : O1RealPre) {g : ℝ} (hg : 0 < g) (m : ℕ) :
    ∃ (K : T18O1C5Consts) (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d)
      (u : Fin m → Space p.d) (θb : ℝ),
      (∀ i J, o1placedCen v u i 0 J = v J) ∧ O1RealAgreeL K P g ∧ 0 < θa ∧ P.a_f + θa < r₀ ∧ r₀ + θa < P.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      (∀ σ, (range (T σ)).Finite) ∧
      (∀ σ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(T σ k).f) ∧
      (∀ σ k, T18O1TemplateOK K (T σ k)) ∧ 0 < θb := by
  obtain ⟨K, θa, r₀, ρ', v, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    o1real_static_inhabited p P hg
  refine ⟨K, θa, r₀, ρ', v, T, fun _ => 0, 1, fun i J => ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, one_pos⟩
  simp [o1placedCen]

/-- **Probe 2 (the hypothesis is the marginal bound in disguise; the marks event cannot make it
vacuous).** `O1PlacedBoxInput` at `η` gives, for its own templates and all large shifts, the marginal
bound `P(no placed template restores) ≤ 2η` at every capped good level and every centre — with no
witness and no marks in the event. So the hypothesis is false whenever the placed templates fail with
probability `> 2η` on a sequence of levels; it cannot be satisfied through a rare marks event (the marks
have probability `≥ 1 − η` for large shifts, `o1p_outer_marks`). -/
theorem o1placed_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (c₁ ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1) (b₂ : ℝ) {η : ℝ}
    (hη : 0 < η) (P : O1RealPre) (g : ℝ)
    (H : O1PlacedBoxInput p D E c c₁ ARev pRev b₂ η P g) :
    ∃ (K : T18O1C5Consts) (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d) (σ₀ : ℤ),
      O1RealAgreeL K P g ∧ (∀ σ k, T18O1TemplateOK K (T σ k)) ∧
      ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (t18o1Place p.ξ.1 c c₁ K (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))} ≤
          ENNReal.ofReal (2 * η) := by
  obtain ⟨K, θa, r₀, ρ', v, T, σR, m, u, θb, hK, -, -, -, -, hρ0, hρ1, -, -, hT, hθb, hR⟩ := H
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨σ₀, hσ₀⟩ := o1p_marginal_of_boxRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hρ0 hρ1 b₂ (o1placedWork p D E c c₁ K T v)
    (o1placed_nullMeasurable_work p hQ hD hDpre hE hEpre c c₁ K T hT v)
    (o1placedCen v u) hθb hη σR hR
  exact ⟨K, v, T, σ₀, hK, hT, fun σ hσ j hj z => hσ₀ σ hσ j hj z⟩

/-- **Probe 3 (the hypothesis is no stronger than Lemma 13.28's conclusion).** The marginal bound for
a finite smooth contract family (with the hypothesis's static data) gives `O1PlacedBoxInput` for
**any** boxes — so the named hypothesis is exactly as strong, up to the factor `2` of Probe 2, as
"some template of a finite family restores with probability `≥ 1 − η`", which is what Lemma 13.28
asserts (text 4096–4098). The marks are a premise the construction may use, not an extra demand. -/
theorem o1placed_box_of_marginal (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev b₂ η : ℝ) (P : O1RealPre) (g : ℝ) (K : T18O1C5Consts) (θa r₀ ρ' : ℝ)
    (v : ℤ → Space p.d) (T : ℤ → ℕ → T18O1Template p.d) (σR : ℤ) {m : ℕ} (u : Fin m → Space p.d)
    {θb : ℝ} (hK : O1RealAgreeL K P g) (hθa : 0 < θa) (hlo : P.a_f + θa < r₀)
    (hhi : r₀ + θa < P.b_f) (hv : ∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) (hρ0 : 0 < ρ')
    (hρ1 : ρ' < 1) (hfin : ∀ σ, (range (T σ)).Finite)
    (hsm : ∀ σ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑(T σ k).f)
    (hT : ∀ σ k, T18O1TemplateOK K (T σ k)) (hθb : 0 < θb)
    (hM : ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
        (t18o1Place p.ξ.1 c c₁ K (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))} ≤
        ENNReal.ofReal η) :
    O1PlacedBoxInput p D E c c₁ ARev pRev b₂ η P g :=
  ⟨K, θa, r₀, ρ', v, T, σR, m, u, θb, hK, hθa, hlo, hhi, hv, hρ0, hρ1, hfin, hsm, hT, hθb,
    fun σ hσ j hj z => (measure_mono inter_subset_right).trans (hM σ hσ j hj z)⟩

/-- **Probe 4 (converse: the named hypothesis asks no more than the target).** For every `q > 0`
there is `η > 0` (depending only on `q` and `pRev`) such that O1-Real's per-trial
`O1RealPlacedInput` at `η` gives `O1PlacedBoxInput` at `q`, with the same constants and templates
(the single-`η` amplification `o1p_marginal_of_trialRestore`, then Probe 3 with no box). -/
theorem o1placed_box_of_realPlaced (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1) {q : ℝ} (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ ∀ (c₁ b₂ : ℝ) (P : O1RealPre) (g : ℝ),
      O1RealPlacedInput p D E c c₁ ARev pRev b₂ η P g →
        O1PlacedBoxInput p D E c c₁ ARev pRev b₂ q P g := by
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨η, hη, hTR⟩ := o1p_marginal_of_trialRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hq
  refine ⟨η, hη, fun c₁ b₂ P g H => ?_⟩
  obtain ⟨K, θa, r₀, ρ', v, T, σR, hK, hθa, hlo, hhi, hv, hρ0, hρ1, hfin, hsm, hT, hR⟩ := H
  obtain ⟨σ₀, hσ₀⟩ := hTR ρ' hρ0 hρ1 b₂ (o1placedWork p D E c c₁ K T v)
    (o1placed_nullMeasurable_work p hQ hD hDpre hE hEpre c c₁ K T hT v) θa hθa σR hR
  exact o1placed_box_of_marginal p D E c c₁ ARev pRev b₂ q P g K θa r₀ ρ' v T σ₀
    (m := 0) Fin.elim0 (θb := 1) hK hθa hlo hhi hv hρ0 hρ1 hfin hsm hT one_pos
    (fun σ hσ j hj z => hσ₀ σ hσ j hj z)

/-- **The named hypothesis and O1-Real's hypothesis are equivalent** (for all inputs): the box form
`O1PlacedBoxInputAll` (construction on the marks event) and the per-trial form `O1RealInputAll`. So
the reduction loses nothing, and the marks in every prescribed box are a free premise. -/
theorem o1placed_inputAll_iff (p : Parameters) : O1PlacedBoxInputAll p ↔ O1RealInputAll p := by
  refine ⟨o1placed_inputAll p, fun H => ?_⟩
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg q hq
  obtain ⟨η, hη, hconv⟩ := o1placed_box_of_realPlaced p hQ hD hDpre hE hEpre c ARev pRev hp0 hp1 hq
  exact hconv c₁ b₂ P g (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ P hP g hg η hη)

end PositiveQMetric

#print axioms PositiveQMetric.o1p_restorationAt_of_boxRestore
#print axioms PositiveQMetric.o1placed_nullMeasurable_work
#print axioms PositiveQMetric.o1RealPlacedInput_holds
#print axioms PositiveQMetric.o1placed_inputAll
#print axioms PositiveQMetric.t18_lemma1328_fixedArms_of_box
#print axioms PositiveQMetric.o1placed_T18F4O1GR
#print axioms PositiveQMetric.o1placed_static_inhabited
#print axioms PositiveQMetric.o1placed_marginal
#print axioms PositiveQMetric.o1placed_box_of_marginal
#print axioms PositiveQMetric.o1placed_box_of_realPlaced
#print axioms PositiveQMetric.o1placed_inputAll_iff
