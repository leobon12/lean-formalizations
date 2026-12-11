import PositiveQMetric.S21.T21R5R3
import PositiveQMetric.S21.T21R5A
import PositiveQMetric.S08.GeodAttachLocal

/-!
# T2 (T21-R5R3-ATT): the attachment conjuncts of `T21R5InputR3`

Finishing plan task T2. The target is the pair of attachment conjuncts of `T21R5InputR3`
(`S21/T21R5R3.lean`):
`T21R5AttachmentInputR (normLGFLaw p.d) (Ecan ·) U_i (s21Unit p 1 0)
  (fun ω x => T21R5GeoContact (Dcomp ω) (Ecan ω) 1 C (AH * s21Unit p 1 0 ω) V_i x)`.

**Verdict on the target as typed: OVER-DEMANDING (two independent defects), not refuted.**

* **F1 (contact class).** `T21R5GeoContact = S21GoodContact ∧ S08GeodesicContact` puts the good
  time and the parent geodesic on two *independent* existential paths. The good-time conjunct is
  met by the zero-length witness at `x` (`t21r5A_goodContact_of_mem`), so the class is exactly
  "points of `V` on a `Dcomp`-geodesic of `K_{0,1}` from `{ρ = 1/2}` to `{ρ = 3}` of `Dcomp`-length
  `≤ A_H s`" (`t2att_geoContact_iff`, `t2att_target_iff_geodesicPoints`). The target then asks
  `Ecan`-access at cost `δ s` from every point of every such `Dcomp`-geodesic. The paper's route to
  access (T1's span contraction, Lemma 13.13) needs the path through `x` to be an `Ecan`-geodesic
  or `Ecan`-near-maximal around `x`; Lemma 13.13 is for weights in `[λ, Λ]` (two-sided), and §13.9
  works with the one-sided `E ≤ C D` only ("No upper point estimate for D will be used", text
  4620–4622). A `Dcomp`-geodesic without near-maximality has no occupation bound in `Ecan`'s shells.
  The statement is true a posteriori (when `Dcomp ∝ Ecan`, which is the theorem being proved), so
  it cannot be refuted; it is not derivable before uniqueness.
* **F2 (form).** `T21R5AttachmentInputR` asks local vertex sets bounded *uniformly in `δ`*
  (`|Vloc δ z m| ≤ C₁ e^{C₂ m}`) with the superexponential first-good-depth tail (8.3). T1
  (`t08ga_collarGeodesicMenuInput`) proves the mesh form (`δ^{-K₁}` menus, certain `Att`), and the
  only consumer (`t21r5r_contact_menus`, inside `t21r5r3_visited_event_shell`) turns the input into
  polynomial menus `|V(δ)| ≤ C δ^{-K₀}` anyway — the paper's own conclusion (text 4235–4242: "each
  endpoint collar has a deterministic menu of size at most Cδ^{-K₀}").

**The retype proved here.** The contacts the consumer accesses (`t21r5r2_menu_data_of_cappedWitness`)
are good times `t₁, t₂` *of the middle piece* `Q` of the capped witness's parent: a unit-speed
`Dcomp`-geodesic of `K_{0,1}` from `{ρ = 1}` to `{ρ = 2}` of length `≤ A_H s`, Euclidean continuous.
At such a time `Ecan(Q a, Q b) ≥ (C/2)(b - a)` on every bracketing interval while
`len_E Q|[a,b] ≤ C (b - a)` (`E ≤ C D`), so `Q` is an `Ecan`-quasi-geodesic around `x` and T1's span
contraction goes through with ratio `θ/(1+θ)`, `θ = C_sh·C/(C/2) = 2 C_sh`
(`t2att_shell_contraction`, `t2att_nested_span_bound`, `t2att_access`).

* `T21R5MidContact`: `T21R5GeoContact` **and** the good time lies on one such middle piece.
* `T21R5MenuInput`: the polynomial-menu form (exactly the conclusion of `t21r5r_contact_menus`).
* `t2att_menuInput_of_attachR`: the target (old class, old form) implies the retyped conjunct, so the
  retype asks less.
* **`t2att_midMenuInput`** (main theorem): the retyped conjunct for `i = 1, 2`, for every canonical
  PreStrong `Ecan`, every rule `Dcomp` with `E ≤ C D` a.s., every `A_H`, every collar `V` inside the
  band `65/64 ≤ ρ ≤ 127/64`, with `U = K_{0,1}`, from `0 < Q p` alone.

**Buffers (F3).** T1's access is inside `K_{0,1}` only (`S08GAVertexAttach` maps into `K`). The
paper's buffers satisfy `V_i ⊂ U_i ⋐ K°` and the counting supports avoid `U_1 ∪ U_2` (text
5019–5038), which is what makes the endpoint sets invariant under the counting shifts (T4d); with
`U_i = K_{0,1}` that invariance is not available. An access path of `Ecan`-cost `< c s` from a
collar point cannot cross the shells bounding a band around the collar once their crossing is
`≥ c s` (`t21r5a_shellZero_strong`), so the access localizes (`t2att_internalEDist_localize`,
`t2att_pointAccess_localize`, `t2att_menuInput_localize`, `t2att_band_escape`):
**`t2att_midMenuInput_band`** gives the retyped conjunct with band buffers `{a ≤ ρ ≤ b} ⋐ K°`.

**The consumer.** `T21R5InputR3A` is `T21R5InputR3` with the two attachment conjuncts replaced by the
retyped conjunct (the rest, `T21R5R3Tail`, verbatim); `t21r5_transferCountDataR3A` is
`t21r5_transferCountDataR3` for it (same binders), `t21r5r3a_of_inputR3` shows R3A asks less than R3,
and `t2att_inputR3A_of_tail` discharges both conjuncts at T2's collars
`V_1 = {9/8 ≤ ρ ≤ 11/8}`, `V_2 = {13/8 ≤ ρ ≤ 15/8}` and buffers `U_1 = {17/16 ≤ ρ ≤ 23/16}`,
`U_2 = {25/16 ≤ ρ ≤ 31/16}` (`γ₁ = 23/16`, `γ₂ = 25/16`), so the field reduces to the tail
(`Interfaces.T21R5TailFieldT2`, `Interfaces.t2att_asm6TransferCountField_of_tailField`); at any
band collars and buffers of T3/T4's choice by `t2att_inputR3A_of_tail_bands`
(`Interfaces.T21R5TailFieldBands`, `Interfaces.t2att_asm6TransferCountField_of_tailFieldBands`).
R3A asks less than R3 and R2 (`t21r5r3a_of_inputR3`, `t21r5r3a_of_inputR2`), so a refutation of R3A
refutes R3 (`t21r5r3a_not_R3_of_not_R3A`); IF-15's sublevel forms are restated for R3A
(`Interfaces.t21r5_sublevelR3A`, …). The §C probes on the retyped class:
`t2att_midContact_length_pos` (no degenerate contact) and `t2att_midContact_of_cappedWitness`
(every capped witness yields a contact in each collar).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ### F1: the good-time conjunct of `T21R5GeoContact` is met by the zero-length witness -/

/-- **The two-sided good-contact class is the set of collar points on a geodesic contact** (for
every `D`, `E`, `C`, `L`, with `V ⊆ K_{0,R}`): the good-time conjunct `S21GoodContact` holds at every
point of `V ∩ K` through the constant curve on `[0, 0]` (`t21r5A_goodContact_of_mem`). -/
theorem t2att_geoContact_iff {d : ℕ} (D E : ExtMetric (Space d)) {R C L : ℝ}
    {V : Set (Space d)} (hVK : V ⊆ cappedConstraint 0 R) (x : Space d) :
    T21R5GeoContact D E R C L V x ↔ x ∈ V ∧ S08GeodesicContact D R L x :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨t21r5A_goodContact_of_mem D E C h.1 (hVK h.1), h.2⟩⟩

/-- **F1 in the target's exact form**: the attachment conjunct of `T21R5InputR3` asks `Ecan`-access
from every collar point of every `Dcomp`-geodesic of `K_{0,1}` from `{ρ = 1/2}` to `{ρ = 3}` of
`Dcomp`-length `≤ A_H s` — no good time is left in the class. -/
theorem t2att_target_iff_geodesicPoints (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    {U V : Set (Space p.d)} (hVK : V ⊆ cappedConstraint 0 1) :
    T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
        (fun ω x => T21R5GeoContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
          (AH * s21Unit p 1 0 ω) V x) ↔
      T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
        (fun ω x => x ∈ V ∧
          S08GeodesicContact (Dcomp ω).toExtMetric 1 (AH * s21Unit p 1 0 ω) x) :=
  ⟨t21r5r_attachR_mono (fun _ x hx => (t2att_geoContact_iff _ _ hVK x).2 hx),
    t21r5r_attachR_mono (fun _ x hx => (t2att_geoContact_iff _ _ hVK x).1 hx)⟩

/-! ### The span contraction for a quasi-geodesic around one time -/

section Deterministic

variable {d : ℕ}

/-- **One shell, for a path that is a quasi-geodesic around `t₀`** (the good-time form of
`S15.constrained_shell_contraction`): the path has `A`-length `≤ Λ·(elapsed time)` and every curve
in `K` joining `P u` to `P v` with `u ≤ t₀ ≤ v` has `A`-length `≥ κ (v - u)`. If all crossing arms
of `cbox x r ⊆ obox x R` (centre `x = P t₀`) are joined in `K` at cost `≤ C_sh` times the arm
lengths, the first-to-last visit span contracts by `θ/(1+θ)`, `θ = C_sh Λ / κ`. -/
theorem t2att_shell_contraction {A : ExtMetric (Space d)} {K : Set (Space d)} {Csh κ Λ : ℝ}
    (hC : 0 ≤ Csh) (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (x : Space d) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r ≤ R)
    (hsuccess : S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R)
      univ K Csh)
    {P : ℝ → Space d} {L t₀ : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hK : MapsTo P (Icc 0 L) K)
    (hlen : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v ≤ ENNReal.ofReal (Λ * (v - u)))
    (hquasi : ∀ u v : ℝ, 0 ≤ u → u ≤ t₀ → t₀ ≤ v → v ≤ L → ∀ (γ : ℝ → Space d) (e f : ℝ),
      A.IsCurve γ e f → MapsTo γ (Icc e f) K → γ e = P u → γ f = P v →
        ENNReal.ofReal (κ * (v - u)) ≤ A.len γ e f)
    (ht₀ : t₀ ∈ Icc 0 L) (hx : P t₀ = x)
    (hstart : P 0 ∉ HigherDimLFPP.DGZ.obox x R) (hend : P L ∉ HigherDimLFPP.DGZ.obox x R) :
    S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
      Csh * Λ / κ / (1 + Csh * Λ / κ) * S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x R) := by
  classical
  set θ : ℝ := Csh * Λ / κ with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hC hΛ) hκ.le
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR
  have hxr : x ∈ HigherDimLFPP.DGZ.cbox x r := fun i => by
    simp only [sub_self, abs_zero]; exact hr
  have ht₀in : t₀ ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox x r) :=
    ⟨ht₀, show P t₀ ∈ HigherDimLFPP.DGZ.cbox x r by rw [hx]; exact hxr⟩
  have hin : (S15.visitTimes P L (HigherDimLFPP.DGZ.cbox x r)).Nonempty := ⟨t₀, ht₀in⟩
  have hout : (S15.visitTimes P L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
    hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
  obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := S15.visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
  obtain ⟨s, t, hs, ht, hst, hspanIn, hallIn⟩ := S15.visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
  have hst₀ : s ≤ t₀ ∧ t₀ ≤ t := hallIn t₀ ht₀in
  have has : a ≤ s := (hlastOut s ⟨hs.1, hnest hs.2⟩).1
  have htb : t ≤ b := (hlastOut t ⟨ht.1, hnest ht.2⟩).2
  have hclosure : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
      (HigherDimLFPP.DGZ.isClosed_cbox x R)
  have hfirstlast : ∀ u ∈ Icc 0 L, P u ∈ closure (HigherDimLFPP.DGZ.obox x R) →
      a ≤ u ∧ u ≤ b := fun u hu hPu => hlastOut u ⟨hu, hclosure hPu⟩
  have havoid := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hambient
    (HigherDimLFPP.DGZ.isOpen_obox x R) ⟨ha.1.1, hab, hb.1.2⟩ hstart hend hfirstlast
  have hPa : P a ∉ HigherDimLFPP.DGZ.obox x R := havoid.1 a ⟨ha.1.1, le_rfl⟩
  have hPb : P b ∉ HigherDimLFPP.DGZ.obox x R := havoid.2 b ⟨le_rfl, hb.1.2⟩
  let Q : ℝ → Space d := fun u => P (a + s - u)
  have hmaps : MapsTo (fun u => a + s - u) (Icc a s) (Icc 0 L) := by
    intro u hu
    constructor <;> linarith [ha.1.1, hs.1.2, hu.1, hu.2]
  have hQ : A.IsCurve Q a s := ⟨has, hP.2.comp (by fun_prop) hmaps⟩
  have hQa : ContinuousOn Q (Icc a s) := hambient.comp (by fun_prop) hmaps
  have hsub₂ : Icc t b ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 hb.1.2
  have hlenQ : A.len Q a s = A.len P a s := A.len_reverse P has
  have hlenas : A.len P a s ≤ ENNReal.ofReal (Λ * (s - a)) := hlen a s ha.1.1 has hs.1.2
  have hlentb : A.len P t b ≤ ENNReal.ofReal (Λ * (b - t)) := hlen t b ht.1.1 htb hb.1.2
  have hfinQ : A.len Q a s < ∞ := by rw [hlenQ]; exact lt_of_le_of_lt hlenas ENNReal.ofReal_lt_top
  have hfinOut : A.len P t b < ∞ := lt_of_le_of_lt hlentb ENNReal.ofReal_lt_top
  have hQK : MapsTo Q (Icc a s) K := fun u hu => hK (hmaps hu)
  have hPK : MapsTo P (Icc t b) K := fun u hu => hK (hsub₂ hu)
  have hQstart : Q a ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [Q] using hs.2
  have hQend : Q s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [Q] using hPa
  obtain ⟨u, hu, v, hv, γ, e, f, hγ, hγK, hγsource, hγtarget, hγlen⟩ :=
    hsuccess Q P a s t b hQ ⟨htb, hP.2.mono hsub₂⟩ hQa (hambient.mono hsub₂)
      hfinQ hfinOut hQK hPK hQstart hQend ht.2 hPb
  -- the connector joins `P (a + s - u)` to `P v` inside `K`, bracketing `t₀`
  have hu1 : 0 ≤ a + s - u := by linarith [ha.1.1, hu.2]
  have hu2 : a + s - u ≤ t₀ := by linarith [hu.1, hst₀.1]
  have hv2 : t₀ ≤ v := hst₀.2.trans hv.1
  have hquasi' : ENNReal.ofReal (κ * (v - (a + s - u))) ≤ A.len γ e f :=
    hquasi (a + s - u) v hu1 hu2 hv2 (hv.2.trans hb.1.2) γ e f hγ (fun z hz => (hγK hz).2)
      hγsource hγtarget
  have harms : A.len Q a s + A.len P t b ≤ ENNReal.ofReal (Λ * (s - a) + Λ * (b - t)) := by
    rw [hlenQ, ENNReal.ofReal_add (mul_nonneg hΛ (sub_nonneg.mpr has))
      (mul_nonneg hΛ (sub_nonneg.mpr htb))]
    exact add_le_add hlenas hlentb
  have hγlen' : A.len γ e f ≤ ENNReal.ofReal (Csh * (Λ * (s - a) + Λ * (b - t))) := by
    refine hγlen.trans ?_
    rw [ENNReal.ofReal_mul hC]
    exact mul_le_mul' le_rfl harms
  have hreal : κ * (v - (a + s - u)) ≤ Csh * (Λ * (s - a) + Λ * (b - t)) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (add_nonneg
      (mul_nonneg hΛ (sub_nonneg.mpr has)) (mul_nonneg hΛ (sub_nonneg.mpr htb))))).mp
      (hquasi'.trans hγlen')
  have hts : κ * (t - s) ≤ Csh * Λ * ((s - a) + (b - t)) := by
    have : t - s ≤ v - (a + s - u) := by linarith [hu.1, hv.1]
    nlinarith
  have hts' : t - s ≤ θ * ((s - a) + (b - t)) := by
    rw [hθdef, div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  rw [hspanIn, hspanOut, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have e1 : (t - s) * (1 + θ) = (t - s) + θ * (t - s) := by ring
  have e2 : θ * (b - a) = θ * ((s - a) + (b - t)) + θ * (t - s) := by ring
  rw [e1, e2]
  linarith

/-- **Nested shells, for a quasi-geodesic around `t₀`** (the good-time form of
`S15.constrained_nested_span_bound`). -/
theorem t2att_nested_span_bound {A : ExtMetric (Space d)} {K : Set (Space d)} {Csh κ Λ b : ℝ}
    (hC : 0 ≤ Csh) (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (hb : 1 ≤ b) (x : Space d) (radius : ℕ → ℝ)
    (hradius : ∀ k, 0 ≤ radius k) (hnested : ∀ k, b * radius (k + 1) ≤ radius k)
    (good : ℕ → Bool)
    (hsuccess : ∀ k, good k → S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (b * radius k)) univ K Csh)
    {P : ℝ → Space d} {L t₀ : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hK : MapsTo P (Icc 0 L) K)
    (hlen : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v ≤ ENNReal.ofReal (Λ * (v - u)))
    (hquasi : ∀ u v : ℝ, 0 ≤ u → u ≤ t₀ → t₀ ≤ v → v ≤ L → ∀ (γ : ℝ → Space d) (e f : ℝ),
      A.IsCurve γ e f → MapsTo γ (Icc e f) K → γ e = P u → γ f = P v →
        ENNReal.ofReal (κ * (v - u)) ≤ A.len γ e f)
    (ht₀ : t₀ ∈ Icc 0 L) (hx : P t₀ = x)
    (hendpoints : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (b * radius k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (b * radius k)) (N : ℕ) :
    S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius N)) ≤
      (Csh * Λ / κ / (1 + Csh * Λ / κ)) ^ ((Finset.range N).filter (fun k => good k)).card *
        L := by
  set q : ℝ := Csh * Λ / κ / (1 + Csh * Λ / κ) with hqdef
  let T : ℕ → ℝ := fun j => S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (b * radius j))
  have hinside (k : ℕ) : radius k ≤ b * radius k := by nlinarith [hradius k]
  have hθ0 : 0 ≤ Csh * Λ / κ := div_nonneg (mul_nonneg hC hΛ) hκ.le
  have hq : 0 ≤ q := div_nonneg hθ0 (by linarith)
  have hstep : ∀ j, T (j + 1) ≤ (if good j then q else 1) * T j := by
    intro j
    have hmon : T (j + 1) ≤ S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius j)) :=
      S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hnested j))
    by_cases hg : good j
    · rw [ite_eq_left hg]
      exact hmon.trans (t2att_shell_contraction hC hκ hΛ x (hradius j) (hinside j)
        (hsuccess j hg) hP hambient hK hlen hquasi ht₀ hx (hendpoints j).1 (hendpoints j).2)
    · rw [ite_eq_right hg, one_mul]
      exact hmon.trans (S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside j)))
  have hbound := S15.span_le_pow_successes hq T good (S15.visitSpan_le P hP.1 _) hstep N
  exact (S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside N))).trans hbound

open Classical in
/-- **Deterministic access for a quasi-geodesic** (`t08ga_access` with the parent replaced by a
path that is an `A`-quasi-geodesic around the contact time `t₀`; the path's endpoints are only
asked to be at cubical distance `≥ R/64` from the contact). If every point of `K_{0,R}` sees vertex
shells at no fewer than half of the `M ≥ 4` window scales, the contact `x = Q t₀` of the band
`R ≤ ρ(x) ≤ 2R` is joined inside `K_{0,R}` to a menu vertex `R·w` within `R/8` of `x` at cost
`≤ Λ(1+C)(θ/(1+θ))^{M/2-2} ℓ`, `θ = CΛ/κ`. -/
theorem t2att_access {A : ExtMetric (Space d)} {C R κ Λ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hΛ : 0 ≤ Λ) (hR : 0 < R) {M : ℕ} (hM : 4 ≤ M)
    (hdens : ∀ x ∈ cappedConstraint (0 : Space d) R,
      M ≤ 2 * {j ∈ s08gaWin R M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite R z j → S08GAVertexShell A C R z j)}.ncard)
    {Q : ℝ → Space d} {ℓ t₀ : ℝ} (hcurve : A.IsCurve Q 0 ℓ) (hQc : ContinuousOn Q (Icc 0 ℓ))
    (hQK : MapsTo Q (Icc 0 ℓ) (cappedConstraint (0 : Space d) R))
    (hlen : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ ℓ → A.len Q u v ≤ ENNReal.ofReal (Λ * (v - u)))
    (hquasi : ∀ u v : ℝ, 0 ≤ u → u ≤ t₀ → t₀ ≤ v → v ≤ ℓ → ∀ (γ : ℝ → Space d) (e f : ℝ),
      A.IsCurve γ e f → MapsTo γ (Icc e f) (cappedConstraint (0 : Space d) R) → γ e = Q u →
        γ f = Q v → ENNReal.ofReal (κ * (v - u)) ≤ A.len γ e f)
    (ht₀ : t₀ ∈ Icc 0 ℓ) {x : Space d} (hQx : Q t₀ = x)
    (hx1 : R ≤ cubicalRadius (x - 0)) (hx2 : cubicalRadius (x - 0) ≤ 2 * R)
    (h0far : R / 64 ≤ cubicalRadius (Q 0 - x)) (hℓfar : R / 64 ≤ cubicalRadius (Q ℓ - x)) :
    ∃ w ∈ s08gaMenu d M, cubicalRadius (R • HigherDimLFPP.ratPt w - x) ≤ R / 8 ∧
      PointAccess A (cappedConstraint (0 : Space d) R) x (R • HigherDimLFPP.ratPt w)
        (Λ * (1 + C) * (C * Λ / κ / (1 + C * Λ / κ)) ^ (M / 2 - 2) * ℓ) := by
  have hℓ0 : 0 ≤ ℓ := ht₀.1.trans ht₀.2
  have hxK : x ∈ cappedConstraint (0 : Space d) R := hQx ▸ hQK ht₀
  set top := s08gaTop R M with htop
  set radius : ℕ → ℝ := fun i => (64 : ℝ) ^ (top - (i : ℤ)) with hraddef
  have hradpos : ∀ i, 0 < radius i := fun i => zpow_pos (by norm_num) _
  have hradle : ∀ i, radius i ≤ R / 4096 := fun i => t08ga_scale_le hR M i
  set good : ℕ → Bool := fun i => decide (∃ z : Space d, cubicalRadius (x - z) < radius i / 2 ∧
      S08GAVertexShell A C R z (top - (i : ℤ))) with hgooddef
  -- near centres are sites
  have hsite : ∀ (i : ℕ) (z : Space d), cubicalRadius (x - z) < radius i / 2 →
      s08gaSite R z (top - (i : ℤ)) := by
    intro i z hz
    have t1 := S15.cubicalRadius_sub_le x z 0
    have t2 := S15.cubicalRadius_sub_le z x 0
    have t3 := S15.cubicalRadius_sub_comm z x
    have t4 := hradle i
    have t5 : radius i = (64 : ℝ) ^ (top - (i : ℤ)) := rfl
    refine ⟨by linarith, by linarith, by rw [← t5]; linarith⟩
  -- the count of good levels
  set S := (Finset.range M).filter fun i => good i = true with hSdef
  have hcount : M ≤ 2 * S.card := by
    refine (hdens x hxK).trans (Nat.mul_le_mul_left 2 ?_)
    have hsub : {j ∈ s08gaWin R M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite R z j → S08GAVertexShell A C R z j)} ⊆
        ((S.image fun i : ℕ => top - (i : ℤ) : Finset ℤ) : Set ℤ) := by
      rintro j ⟨hjW, z, hz, hzV⟩
      simp only [s08gaWin, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_range] at hjW
      obtain ⟨i, hi, rfl⟩ := hjW
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, rfl⟩
      simp only [hgooddef, decide_eq_true_eq]
      exact ⟨z, hz, hzV (hsite i z hz)⟩
    calc _ ≤ ((S.image fun i : ℕ => top - (i : ℤ) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (S.image fun i : ℕ => top - (i : ℤ)).card := Set.ncard_coe_finset _
      _ ≤ S.card := Finset.card_image_le
  have hS2 : 2 ≤ S.card := by omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  set ks := S.max' hSne with hksdef
  have hksS : ks ∈ S := S.max'_mem hSne
  have hksM : ks < M := Finset.mem_range.1 (Finset.mem_filter.1 hksS).1
  have hksgood : good ks = true := (Finset.mem_filter.1 hksS).2
  have hks1 : 1 ≤ ks := by
    by_contra h
    have hsub : S ⊆ {0} := fun i hi => by
      have := S.le_max' i hi
      rw [Finset.mem_singleton]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  set N := ks - 1 with hNdef
  set n := ((Finset.range N).filter fun i => good i = true).card with hndef
  have hcountN : S.card ≤ n + 2 := by
    have hsub : S ⊆ ((Finset.range N).filter fun i => good i = true) ∪ {N, ks} := by
      intro i hi
      have hle := S.le_max' i hi
      have hgi := (Finset.mem_filter.1 hi).2
      rcases lt_or_ge i N with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, hgi⟩)
      · apply Finset.mem_union_right
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ n + ({N, ks} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ n + 2 := by gcongr; exact Finset.card_le_two
  have hnM : M / 2 - 2 ≤ n := by omega
  -- the vertex shell at the deepest good level
  have hks' := hksgood
  simp only [hgooddef, decide_eq_true_eq] at hks'
  obtain ⟨z, hz, hAll, k, hk, w, hw, hv1, hv2, hatt⟩ := hks'
  set rs := radius ks with hrsdef
  have hrs : 0 < rs := hradpos ks
  have hNks : radius N = 64 * rs := by
    simp only [hraddef, hrsdef]
    rw [show top - (ks : ℤ) = (top - (N : ℤ)) - 1 by omega, zpow_sub_one₀ (by norm_num)]
    field_simp
  -- nested shells and the span bound
  have hnested : ∀ i, 64 * radius (i + 1) ≤ radius i := fun i => by
    apply le_of_eq
    simp only [hraddef]
    rw [show top - (i : ℤ) = (top - ((i + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num)]
    ring
  have hsucc : ∀ i, good i = true → S15.AllArmAnnulus A
      (HigherDimLFPP.DGZ.cbox x (radius i)) (HigherDimLFPP.DGZ.obox x (64 * radius i)) univ
      (cappedConstraint (0 : Space d) R) C := by
    intro i hi
    simp only [hgooddef, decide_eq_true_eq] at hi
    obtain ⟨z', hz', hA', -⟩ := hi
    have e : (64 : ℝ) ^ (top - (i : ℤ)) = radius i := rfl
    rw [e] at hA'
    exact S15.AllArmAnnulus.mono hA' (S15.cbox_subset_cbox_of_near hz')
      (S15.obox_subset_obox_of_near hz') subset_rfl
  have hfar : ∀ i, ∀ y : Space d, R / 64 ≤ cubicalRadius (y - x) →
      y ∉ HigherDimLFPP.DGZ.obox x (64 * radius i) := by
    intro i y hy hin
    have h1 := S15.cubicalRadius_lt_of_mem_obox (by positivity) hin
    have h2 := hradle i
    linarith
  have hend : ∀ i, Q 0 ∉ HigherDimLFPP.DGZ.obox x (64 * radius i) ∧
      Q ℓ ∉ HigherDimLFPP.DGZ.obox x (64 * radius i) := fun i =>
    ⟨hfar i _ h0far, hfar i _ hℓfar⟩
  have hspan := t2att_nested_span_bound hC hκ hΛ (by norm_num : (1 : ℝ) ≤ 64) x radius
    (fun i => (hradpos i).le) hnested good hsucc hcurve hQc hQK hlen hquasi ht₀ hQx hend N
  -- first and last visits of `cbox x (64 rs)`
  have hxbox : ∀ r : ℝ, 0 ≤ r → x ∈ HigherDimLFPP.DGZ.cbox x r := fun r hr i => by
    simp only [sub_self, abs_zero]; exact hr
  have hvisit : (S15.visitTimes Q ℓ (HigherDimLFPP.DGZ.cbox x (radius N))).Nonempty :=
    ⟨t₀, ht₀, Set.mem_preimage.2 (by rw [hQx]; exact hxbox _ (hradpos N).le)⟩
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hspaneq, hall⟩ :=
    S15.visitSpan_attained hQc (HigherDimLFPP.DGZ.isClosed_cbox _ _) hvisit
  have hw₀ab : a₁ ≤ t₀ ∧ t₀ ≤ b₁ :=
    hall t₀ ⟨ht₀, Set.mem_preimage.2 (by rw [hQx]; exact hxbox _ (hradpos N).le)⟩
  have hb₁out : Q b₁ ∉ HigherDimLFPP.DGZ.obox x (radius N) := by
    have hcl : closure (HigherDimLFPP.DGZ.obox x (radius N)) ⊆
        HigherDimLFPP.DGZ.cbox x (radius N) :=
      closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox _ _)
        (HigherDimLFPP.DGZ.isClosed_cbox _ _)
    have hN64 : radius N = 64 * radius ks := hNks
    have h0 : Q 0 ∉ HigherDimLFPP.DGZ.obox x (radius N) := by
      rw [hN64]; exact (hend ks).1
    have hℓ' : Q ℓ ∉ HigherDimLFPP.DGZ.obox x (radius N) := by
      rw [hN64]; exact (hend ks).2
    have key := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hQc
      (HigherDimLFPP.DGZ.isOpen_obox _ _) ⟨ha₁.1.1, hab₁, hb₁.1.2⟩ h0 hℓ'
      (fun t ht hct => hall t ⟨ht, hcl hct⟩)
    exact key.2 b₁ ⟨le_rfl, hb₁.1.2⟩
  -- the terminal arm `Q|[t₀, b₁]`
  have hw₀b₁ : t₀ ≤ b₁ := hw₀ab.2
  have hsubI : Icc t₀ b₁ ⊆ Icc 0 ℓ := Icc_subset_Icc ht₀.1 hb₁.1.2
  have harmC : A.IsCurve Q t₀ b₁ := ⟨hw₀b₁, hcurve.2.mono hsubI⟩
  have harmlen : A.len Q t₀ b₁ ≤ ENNReal.ofReal (Λ * (b₁ - t₀)) := hlen t₀ b₁ ht₀.1 hw₀b₁ hb₁.1.2
  have hxz : x ∈ HigherDimLFPP.DGZ.cbox z (2 * (64 : ℝ) ^ (top - (ks : ℤ))) := by
    intro i
    have h1 := abs_apply_le_cubicalRadius (x - z) i
    simp only [PiLp.sub_apply] at h1
    have e : (64 : ℝ) ^ (top - (ks : ℤ)) = rs := rfl
    rw [e]
    have : cubicalRadius (x - z) < rs / 2 := hz
    linarith
  have hb₁z : Q b₁ ∉ HigherDimLFPP.DGZ.obox z (32 * (64 : ℝ) ^ (top - (ks : ℤ))) := by
    intro hin
    have e : (64 : ℝ) ^ (top - (ks : ℤ)) = rs := rfl
    rw [e] at hin
    apply hb₁out
    rw [hNks]
    exact S15.obox_subset_obox_of_near hz hin
  obtain ⟨hvK, hattach⟩ := hatt
  obtain ⟨t', ht', γ, e, f, hγ, hγK, hγe, hγf, hγlen⟩ := hattach Q t₀ b₁ harmC
    (hQc.mono hsubI) (lt_of_le_of_lt harmlen ENNReal.ofReal_lt_top) (hQK.mono_left hsubI)
    (by rw [hQx]; exact hxz) hb₁z
  -- lengths
  set ρ := C * Λ / κ / (1 + C * Λ / κ) with hρdef
  have hθ0 : 0 ≤ C * Λ / κ := div_nonneg (mul_nonneg hC hΛ) hκ.le
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 (by linarith)
  have hρ1 : ρ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hspanN : b₁ - a₁ ≤ ρ ^ n * ℓ := by rw [← hspaneq]; exact hspan
  have hpow : ρ ^ n ≤ ρ ^ (M / 2 - 2) := pow_le_pow_of_le_one hρ0 hρ1 hnM
  have harm_le : b₁ - t₀ ≤ ρ ^ (M / 2 - 2) * ℓ := by
    have h1 : ρ ^ n * ℓ ≤ ρ ^ (M / 2 - 2) * ℓ := mul_le_mul_of_nonneg_right hpow hℓ0
    linarith [hw₀ab.1]
  -- the menu vertex
  have hkM : k < 12 * M + 18 := by
    refine t08ga_level_lt hR hksM ?_
    have e : s08gaTop R M - (ks : ℤ) - 1 = top - (ks : ℤ) - 1 := rfl
    rw [e]; exact hk
  refine ⟨w, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hkM, hw⟩, ?_, hxK, hvK, ?_⟩
  · have t1 := S15.cubicalRadius_sub_le (R • HigherDimLFPP.ratPt w) z x
    have t2 := S15.cubicalRadius_sub_comm z x
    have e : (64 : ℝ) ^ (top - (ks : ℤ)) = rs := rfl
    rw [e] at hv2
    have : cubicalRadius (x - z) < rs / 2 := hz
    have := hradle ks
    linarith
  · -- internal triangle through `Q t'`
    have ht'I : t' ∈ Icc 0 ℓ := hsubI ht'
    have hsub' : Icc t₀ t' ⊆ Icc 0 ℓ := Icc_subset_Icc ht₀.1 (ht'.2.trans hb₁.1.2)
    have h1 : A.internal (cappedConstraint (0 : Space d) R) (⟨x, hxK⟩, ⟨Q t', hQK ht'I⟩) ≤
        ENNReal.ofReal (Λ * (t' - t₀)) := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) (P := Q) (a := t₀) (b := t')
        ⟨ht'.1, hcurve.2.mono hsub'⟩ (hQK.mono_left hsub')
      have e1 : (⟨x, hxK⟩ : cappedConstraint (0 : Space d) R) =
          ⟨Q t₀, hQK (left_mem_Icc.mpr ht'.1 |> hsub')⟩ := Subtype.ext hQx.symm
      rw [e1]
      exact this.trans (hlen t₀ t' ht₀.1 ht'.1 ht'I.2)
    have h2 : A.internal (cappedConstraint (0 : Space d) R) (⟨Q t', hQK ht'I⟩,
        ⟨R • HigherDimLFPP.ratPt w, hvK⟩) ≤ A.len γ e f := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) hγ hγK
      have e1 : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space d) R) =
          ⟨Q t', hQK ht'I⟩ := Subtype.ext hγe
      have e2 : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space d) R) =
          ⟨R • HigherDimLFPP.ratPt w, hvK⟩ := Subtype.ext hγf
      rw [e1, e2] at this
      exact this
    have htri := A.internal_triangle (cappedConstraint (0 : Space d) R) ⟨x, hxK⟩
      ⟨Q t', hQK ht'I⟩ ⟨R • HigherDimLFPP.ratPt w, hvK⟩
    have hb₁t' : 0 ≤ b₁ - t₀ := by linarith
    refine htri.trans ((add_le_add h1 (h2.trans (hγlen.trans
      (mul_le_mul' le_rfl harmlen)))).trans ?_)
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg hΛ (by linarith [ht'.1]))
      (mul_nonneg hC (mul_nonneg hΛ hb₁t'))]
    apply ENNReal.ofReal_le_ofReal
    have h3 : t' - t₀ ≤ b₁ - t₀ := by linarith [ht'.2]
    have h4 : Λ * (1 + C) * (b₁ - t₀) ≤ Λ * (1 + C) * (ρ ^ (M / 2 - 2) * ℓ) :=
      mul_le_mul_of_nonneg_left harm_le (by positivity)
    have h5 : Λ * (t' - t₀) ≤ Λ * (b₁ - t₀) := mul_le_mul_of_nonneg_left h3 hΛ
    nlinarith

end Deterministic

/-! ### The retyped conjunct: one-path good contacts, polynomial menus -/

/-- **One-path two-sided good contact** (the repair of F1): a two-sided good contact
(`T21R5GeoContact`) whose good time lies on **one** middle piece `Q`, a Euclidean-continuous
unit-speed `D`-geodesic of `K_{0,R}` from `{ρ = R}` to `{ρ = 2R}` of `D`-length `≤ L`. This is the
data `t21r5r2_menu_data_of_cappedWitness` has at the two accessed contacts `Q t₁`, `Q t₂` (the
middle piece of the capped witness's parent and its good times). -/
def T21R5MidContact {d : ℕ} (D E : ExtMetric (Space d)) (R C L : ℝ) (V : Set (Space d))
    (x : Space d) : Prop :=
  T21R5GeoContact D E R C L V x ∧
    ∃ (ℓ : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      ConstrainedGeodesic D (cappedConstraint (0 : Space d) R) Q 0 ℓ ∧
      HasUnitSpeedOn (D.pt ∘ fun t => (Q t : Space d)) (Icc 0 ℓ) ∧
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 ℓ) ∧ ℓ ≤ L ∧
      cubicalRadius ((Q 0 : Space d) - 0) = R ∧ cubicalRadius ((Q ℓ : Space d) - 0) = 2 * R ∧
      ∃ t ∈ Icc 0 ℓ, S21GoodTime E (cappedConstraint (0 : Space d) R) Q ℓ C (C / 2) t ∧
        (Q t : Space d) = x

/-- **The attachment input in polynomial-menu form** (the repair of F2): for every tolerance `ζ`,
deterministic rational menus `V(δ)` of size `≤ C_m δ^{-K₀}` such that, outside probability `ζ`,
every contact reaches a vertex of `V(δ)` in `U`'s internal metric at cost `δ s`. This is verbatim
the conclusion of `t21r5r_contact_menus`, the only use the consumer makes of
`T21R5AttachmentInputR` (paper, text 4235–4242). -/
def T21R5MenuInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ExtMetric (Space d)) (U : Set (Space d)) (s : Ω → ℝ)
    (Contact : Ω → Space d → Prop) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ K₀ Cm δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Ioo 0 δ₀,
    ∃ V : Finset (Fin d → ℚ), (V.card : ℝ) ≤ Cm * δ ^ (-K₀) ∧
      P {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)} ≤
        ENNReal.ofReal ζ

/-- The menu form is antitone in the contact class. -/
theorem t2att_menuInput_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ExtMetric (Space d)} {U : Set (Space d)} {s : Ω → ℝ}
    {Contact Contact' : Ω → Space d → Prop} (hsub : ∀ ω x, Contact' ω x → Contact ω x)
    (h : T21R5MenuInput P A U s Contact) : T21R5MenuInput P A U s Contact' := by
  intro ζ hζ
  obtain ⟨K₀, Cm, δ₀, hδ₀, hδ₀1, hmenu⟩ := h ζ hζ
  refine ⟨K₀, Cm, δ₀, hδ₀, hδ₀1, fun δ hδ => ?_⟩
  obtain ⟨V, hV, hP⟩ := hmenu δ hδ
  refine ⟨V, hV, (measure_mono ?_).trans hP⟩
  intro ω hω hall
  exact hω fun x hx => hall x (hsub ω x hx)

/-- The δ-indexed attachment input gives the menu form (`t21r5r_contact_menus`) for a bounded
contact class. -/
theorem t2att_menuInput_of_attachR {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d)) (U : Set (Space d)) (s : Ω → ℝ)
    (Contact : Ω → Space d → Prop) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω x, Contact ω x → cubicalRadius x ≤ B)
    (hin : T21R5AttachmentInputR P A U s Contact) : T21R5MenuInput P A U s Contact :=
  fun _ hζ => t21r5r_contact_menus P A U s Contact hB0 hB hin hζ

/-- **The retype asks less**: the target conjunct of `T21R5InputR3` (old class, δ-indexed local
form) implies the retyped conjunct (one-path class, menu form), for every `V ⊆ K_{0,1}`. -/
theorem t2att_midMenu_of_target (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    {U V : Set (Space p.d)} (hVK : V ⊆ cappedConstraint 0 1)
    (h : T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U
      (s21Unit p 1 0) (fun ω x => T21R5GeoContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V x)) :
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V x) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  refine t2att_menuInput_mono (fun ω x hx => hx.1) ?_
  refine t2att_menuInput_of_attachR _ _ _ _ _ (B := 4) (by norm_num) (fun ω x hx => ?_) h
  have hxK := hVK hx.1.1
  have h4 : cubicalRadius (x - 0) ≤ 4 * 1 := hxK.2
  rw [sub_zero] at h4
  linarith

open Classical in
/-- **T2, retyped (main theorem).** For every canonical PreStrong rule `Ecan` (in particular a
canonical strong one), every rule `Dcomp` with `Ecan ≤ C·Dcomp` almost surely, every cap `A_H` and
every collar `V` in the band `65/64 ≤ ρ ≤ 127/64`, the one-path good contacts of the middle pieces
(`T21R5MidContact … 1 C (A_H s) V`) have deterministic polynomial `Ecan`-menus in
`U = K_{0,1}` at accuracy `δ s` (`T21R5MenuInput`), from `0 < Q p` alone.

Route: T1's vertex-shell density at radius one (`t08ga_density`, from `t08ga_localVertexShell`),
the quasi-geodesic access `t2att_access` with `Λ = C` (`len_E ≤ C len_D`) and `κ = C/2` (the good
time), and T1's menu `s08gaMenu d (2(n₁ + b N(δ)) + 4)`. -/
theorem t2att_midMenuInput (p : Parameters) (hQ : 0 < Q p) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hpre : PreStrong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {V : Set (Space p.d)}
    (hV : ∀ x ∈ V, 65 / 64 ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ 127 / 64) :
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) (cappedConstraint 0 1)
      (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V x) := by
  intro ζ hζ
  obtain ⟨Csh, hCsh, Cc, hCc, hdens⟩ := t08ga_density (t08ga_localVertexShell p hQ)
  have hdE := hdens Ecan hcan hpre
  set κ : ℝ := C / 2 with hκdef
  have hκ : 0 < κ := by positivity
  set ρ : ℝ := Csh * C / κ / (1 + Csh * C / κ) with hρdef
  have hθ0 : 0 ≤ Csh * C / κ := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set A' : ℝ := max AH 1 with hA'
  have hA'pos : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Kc : ℝ := C * (1 + Csh) * A' with hKc
  have hKcpos : 0 < Kc := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / Kc by positivity) hρ1
  set n₁ := max n ⌈Real.log (Cc / ζ)⌉₊ with hn₁def
  have hn₁ : Kc * ρ ^ n₁ ≤ 1 := by
    have h1 : ρ ^ n₁ ≤ ρ ^ n := pow_le_pow_of_le_one hρ0 hρ1.le (le_max_left _ _)
    have h2 : ρ ^ n * Kc < 1 := (lt_div_iff₀ hKcpos).1 hn
    calc Kc * ρ ^ n₁ ≤ Kc * ρ ^ n := mul_le_mul_of_nonneg_left h1 hKcpos.le
      _ ≤ 1 := by linarith
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
  have hcost : ∀ δ : ℝ, 0 < δ → Kc * ρ ^ (n₁ + b * t08gaN δ) ≤ δ := by
    intro δ hδ
    have h1 : ρ ^ (n₁ + b * t08gaN δ) ≤ ρ ^ n₁ * (1 / 2) ^ t08gaN δ := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hρ0 _) hb.le _)
        (pow_nonneg hρ0 _)
    have h2 := t08gaN_spec hδ
    have h3 : ρ ^ n₁ * (1 / 2) ^ t08gaN δ ≤ ρ ^ n₁ * δ :=
      mul_le_mul_of_nonneg_left h2.le (pow_nonneg hρ0 _)
    calc Kc * ρ ^ (n₁ + b * t08gaN δ) ≤ Kc * (ρ ^ n₁ * δ) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) hKcpos.le
      _ = (Kc * ρ ^ n₁) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hn₁ hδ.le
      _ = δ := one_mul δ
  refine ⟨((24 * b * (p.d + 1) : ℕ) : ℝ),
    (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * 2 ^ (24 * b * (p.d + 1)), 1 / 2, by norm_num,
    by norm_num, fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2.trans (by norm_num)
  set N := t08gaN δ with hN
  set M := 2 * (n₁ + b * N) + 4 with hM
  refine ⟨s08gaMenu p.d M, ?_, ?_⟩
  · -- menu size
    have hNle := t08gaN_le hδ0 hδ1
    rw [Real.rpow_neg hδ0.le, Real.rpow_natCast]
    have hcard := t08ga_menu_card p.d M
    have hcardR : ((s08gaMenu p.d M).card : ℝ) ≤
        (2 : ℝ) ^ ((12 * M + 23) * (p.d + 1)) := by exact_mod_cast hcard
    have e : (12 * M + 23) * (p.d + 1) =
        (24 * n₁ + 71) * (p.d + 1) + N * (24 * b * (p.d + 1)) := by rw [hM]; ring
    rw [e, pow_add, pow_mul (2 : ℝ) N] at hcardR
    refine hcardR.trans ?_
    have hK : ((2 : ℝ) ^ N) ^ (24 * b * (p.d + 1)) ≤ (2 / δ) ^ (24 * b * (p.d + 1)) :=
      pow_le_pow_left₀ (by positivity) hNle _
    calc (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * ((2 : ℝ) ^ N) ^ (24 * b * (p.d + 1))
        ≤ (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * (2 / δ) ^ (24 * b * (p.d + 1)) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * 2 ^ (24 * b * (p.d + 1)) *
            (δ ^ (24 * b * (p.d + 1)))⁻¹ := by
          rw [div_pow, div_eq_mul_inv]; ring
  · -- the failure event
    set Bd : Set (Distribution p.d) := {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) 1,
        M ≤ 2 * {j ∈ s08gaWin 1 M | ∃ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell (i11Metric Ecan h) Csh 1 z j)}.ncard} with hBd
    set Bc : Set (Distribution p.d) := {g | ¬ ∀ x y, (Ecan g).toExtMetric (x, y) ≤
        ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)} with hBc
    have hsub : {ω | ¬ ∀ x, T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V x → ∃ v ∈ s08gaMenu p.d M,
          RationalAccess (Ecan ω).toExtMetric (cappedConstraint 0 1) x v
            (δ * s21Unit p 1 0 ω)} ⊆ Bd ∪ Bc := by
      intro ω hω
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      obtain ⟨hgd, hgc⟩ := hnot
      simp only [hBd, mem_ofPred_eq, not_not] at hgd
      simp only [hBc, mem_ofPred_eq, not_not] at hgc
      apply hω
      intro x hx
      obtain ⟨⟨⟨hxV, -⟩, -⟩, ℓ, Qm, hQgeo, hunit, hcont, hℓL, hQ0, hQℓ, t, ht, hgood, hQt⟩ := hx
      set E := (Ecan ω).toExtMetric with hEdef
      set D := (Dcomp ω).toExtMetric with hDdef
      set s := s21Unit p 1 0 ω with hsdef
      set Q' : ℝ → Space p.d := fun u => (Qm u : Space p.d) with hQ'def
      have hs : 0 < s := s21Unit_pos p one_pos 0 ω
      have hcurveE : E.IsCurve Q' 0 ℓ := ⟨hQgeo.1.1,
        (ExtMetric.lipschitz_identity_of_dist_le (k := C.toNNReal) hgc).continuous.comp_continuousOn
          hQgeo.1.2⟩
      have hlenE : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ ℓ →
          E.len Q' u v ≤ ENNReal.ofReal (C * (v - u)) := by
        intro u v hu huv hv
        have hl : D.len Q' u v = ENNReal.ofReal (v - u) :=
          curveLength_of_hasUnitSpeedOn hunit ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
        calc E.len Q' u v ≤ ENNReal.ofReal C * D.len Q' u v :=
              ExtMetric.len_le_mul_of_dist_le hgc Q' u v
          _ = ENNReal.ofReal (C * (v - u)) := by rw [hl, ENNReal.ofReal_mul hC.le]
      have hquasiE : ∀ u v : ℝ, 0 ≤ u → u ≤ t → t ≤ v → v ≤ ℓ → ∀ (γ : ℝ → Space p.d) (e f : ℝ),
          E.IsCurve γ e f → MapsTo γ (Icc e f) (cappedConstraint (0 : Space p.d) 1) → γ e = Q' u → γ f = Q' v →
            ENNReal.ofReal (κ * (v - u)) ≤ E.len γ e f := by
        intro u v hu hut htv hv γ e f hγ hγK hγe hγf
        have hgt := hgood u v hu hut htv hv
        have hfin : E.internal (cappedConstraint (0 : Space p.d) 1) (Qm u, Qm v) ≠ ⊤ :=
          s21_subarc_internal_ne_top D E (cappedConstraint (0 : Space p.d) 1) Qm hC hgc hQgeo.1 hunit
            ⟨hu, hut.trans (htv.trans hv)⟩ ⟨hu.trans (hut.trans htv), hv⟩
        have hint : E.internal (cappedConstraint (0 : Space p.d) 1) (Qm u, Qm v) ≤ E.len γ e f := by
          have := E.internal_le_len (cappedConstraint (0 : Space p.d) 1) hγ hγK
          have e1 : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space p.d) 1) = Qm u := Subtype.ext hγe
          have e2 : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space p.d) 1) = Qm v := Subtype.ext hγf
          rw [e1, e2] at this
          exact this
        have hreal : κ * (v - u) ≤ (E.internal (cappedConstraint (0 : Space p.d) 1) (Qm u, Qm v)).toReal := by
          rw [hκdef]; linarith
        calc ENNReal.ofReal (κ * (v - u)) ≤ ENNReal.ofReal ((E.internal (cappedConstraint (0 : Space p.d) 1) (Qm u, Qm v)).toReal) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = E.internal (cappedConstraint (0 : Space p.d) 1) (Qm u, Qm v) := ENNReal.ofReal_toReal hfin
          _ ≤ E.len γ e f := hint
      have hx01 := hV x hxV
      have hband1 : 1 ≤ cubicalRadius (x - 0) := by linarith [hx01.1]
      have hband2 : cubicalRadius (x - 0) ≤ 2 * 1 := by linarith [hx01.2]
      have h0far : 1 / 64 ≤ cubicalRadius (Q' 0 - x) := by
        have t1 := S15.cubicalRadius_sub_le x (Q' 0) 0
        have t2 := S15.cubicalRadius_sub_comm x (Q' 0)
        have t3 : cubicalRadius (Q' 0 - 0) = 1 := hQ0
        linarith [hx01.1]
      have hℓfar : 1 / 64 ≤ cubicalRadius (Q' ℓ - x) := by
        have t1 := S15.cubicalRadius_sub_le (Q' ℓ) x 0
        have t3 : cubicalRadius (Q' ℓ - 0) = 2 * 1 := hQℓ
        linarith [hx01.2]
      obtain ⟨w, hwM, -, hacc⟩ := t2att_access (A := E) (R := 1) hCsh hκ hC.le one_pos
        (M := M) (by omega) hgd hcurveE hcont (fun u _ => (Qm u).2) hlenE hquasiE ht hQt hband1
        hband2 (by simpa using h0far) (by simpa using hℓfar)
      refine ⟨w, hwM, ?_⟩
      have e1 : (1 : ℝ) • HigherDimLFPP.ratPt w = HigherDimLFPP.ratPt w := one_smul ℝ _
      rw [e1] at hacc
      obtain ⟨hxU, hpU, hle⟩ := hacc
      refine ⟨hxU, hpU, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hdiv : M / 2 - 2 = n₁ + b * N := by omega
      rw [hdiv]
      have hℓA : ℓ ≤ A' * s :=
        hℓL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
      have hk := hcost δ hδ0
      calc C * (1 + Csh) * ρ ^ (n₁ + b * N) * ℓ
          ≤ C * (1 + Csh) * ρ ^ (n₁ + b * N) * (A' * s) :=
            mul_le_mul_of_nonneg_left hℓA (by positivity)
        _ = (Kc * ρ ^ (n₁ + b * N)) * s := by rw [hKc]; ring
        _ ≤ δ * s := mul_le_mul_of_nonneg_right hk hs.le
    have hlog : Real.log (Cc / ζ) ≤ (M : ℝ) := by
      have h1 : Real.log (Cc / ζ) ≤ (⌈Real.log (Cc / ζ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.log (Cc / ζ)⌉₊ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast le_max_right _ _
      have h3 : (n₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show n₁ ≤ M by omega)
      linarith
    have hexp : Real.exp (-(M : ℝ)) ≤ ζ / Cc := by
      calc Real.exp (-(M : ℝ)) ≤ Real.exp (-Real.log (Cc / ζ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = ζ / Cc := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc _ ≤ normLGFLaw p.d (Bd ∪ Bc) := measure_mono hsub
      _ ≤ normLGFLaw p.d Bd + normLGFLaw p.d Bc := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Cc * Real.exp (-(M : ℝ))) + 0 :=
          add_le_add (hdE M (by omega)) (le_of_eq (ae_iff.1 hcomp))
      _ ≤ ENNReal.ofReal ζ := by
          rw [add_zero]
          apply ENNReal.ofReal_le_ofReal
          calc Cc * Real.exp (-(M : ℝ)) ≤ Cc * (ζ / Cc) :=
                mul_le_mul_of_nonneg_left hexp hCc.le
            _ = ζ := by field_simp


/-! ### The consumer with the retyped conjunct

`t21r5_transferCountDataR3`'s chain restated with the menu-form, one-path-class conjunct
(`T21R5MenuInput … T21R5MidContact …`) in place of `T21R5AttachmentInputR … T21R5GeoContact …`.
Only the attachment plumbing changes: the capped witness's accessed contacts are good times of its
middle piece, which is exactly a `T21R5MidContact`. -/

/-- The attachment property at one-path good contacts (`T21R5GeoAttachment` restricted to
`T21R5MidContact`). -/
def T21R5MidAttachment {d : ℕ} (A B : ExtMetric (Space d)) (R C L r : ℝ)
    (V U M : Set (Space d)) : Prop :=
  ∀ x, T21R5MidContact A B R C L V x → ∃ q ∈ M, x ∈ s21EndpointSet B V U q r

/-- Rational accesses of all one-path good contacts give the attachment property. -/
theorem t2att_midAttachment_of_access {d : ℕ} (A B : ExtMetric (Space d)) (R C L r : ℝ)
    (V U : Set (Space d)) (W : Finset (Fin d → ℚ))
    (h : ∀ x, T21R5MidContact A B R C L V x → ∃ v ∈ W, RationalAccess B U x v r) :
    T21R5MidAttachment A B R C L r V U (HigherDimLFPP.ratPt '' (W : Set (Fin d → ℚ))) := by
  intro x hx
  obtain ⟨v, hv, hxU, hvU, hacc⟩ := h x hx
  exact ⟨HigherDimLFPP.ratPt v, ⟨v, hv, rfl⟩, hx.1.1.1, hacc⟩


open LQGMetric.MetricGeometry in
/-- `t21r5r2_menu_data_of_cappedWitness` with the attachment at **one-path** good contacts
(`T21R5MidAttachment`; the accessed contacts are good times of the middle piece `Q`): the two accessed contacts are points of the capped witness's parent
(`s08pa_geodesicContact_of_parent`). -/
theorem t2att_menu_data_of_cappedWitness {d : ℕ} (A B : ExtMetric (Space d))
    {R C u s AH a₀ ℓ₀ η δ β₁ β₁' β₂ β₂' : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hs : 0 < s) (huC : u ≤ C)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hη : 0 ≤ η) (hbad : (C - u) * AH * 10 < C * a₀) (hδ : (C - u) * AH + 4 * η ≤ δ)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hcross₁ : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - 0) = β₁ * R → cubicalRadius ((y : Space d) - 0) = β₁' * R →
        ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y))
    (hcross₂ : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - 0) = β₂ * R → cubicalRadius ((y : Space d) - 0) = β₂' * R →
        ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y))
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₂, ENNReal.ofReal (ℓ₀ * s) ≤
      LQGMetric.MetricGeometry.internalEDist (A.pt '' cappedConstraint 0 R) (A.pt x) (A.pt y))
    (hatt₁ : T21R5MidAttachment A B R C (AH * s) (η * s) V₁ U₁ M₁)
    (hatt₂ : T21R5MidAttachment A B R C (AH * s) (η * s) V₂ U₂ M₂)
    (hW : CappedWitness A B 0 R u s AH) :
    S21MenuEndpointData A B (cappedConstraint 0 R) V₁ V₂ U₁ U₂ M₁ M₂ C s η δ ℓ₀ AH := by
  set K := cappedConstraint (0 : Space d) R with hK
  obtain ⟨a, b, P, u', v', hab, hgeo, hunit, hcont, hlenb, hPa, hPb, hau, huv, hvb, hPu, hPv,
    hband, hratio⟩ := hW
  have hlenab : A.len (fun t => (P t : Space d)) a b = ENNReal.ofReal (b - a) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hfin : A.internal K (P a, P b) ≠ ⊤ := by
    rw [← hgeo.2, hlenab]; exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A K P u' v' :=
    constrained_geodesic_subconstraint A (subset_refl K) P hgeo hfin hau huv.le hvb
  set L₀ := v' - u' with hL₀def
  let Q : ℝ → K := fun t => P (t + u')
  have hQgeo : ConstrainedGeodesic A K Q 0 L₀ := constrainedGeodesic_shift A K hsub
  have hQunit : HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L₀) := by
    have h1 : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc (0 + u') (L₀ + u')) := by
      rw [zero_add, hL₀def, sub_add_cancel]
      exact hasUnitSpeedOn_mono_Icc hunit hau hvb
    exact PositiveQMetric.hasUnitSpeedOn_comp_add h1
  have hL₀ : 0 < L₀ := by rw [hL₀def]; linarith
  have hL₀AH : L₀ ≤ AH * s := by rw [hL₀def]; linarith
  have hCu : 0 ≤ C - u := by linarith
  have e0 : Q 0 = P u' := by show P (0 + u') = P u'; rw [zero_add]
  have eL : Q L₀ = P v' := by show P (v' - u' + u') = P v'; rw [sub_add_cancel]
  -- near-maximality of the middle piece
  have hlenuv : A.len (fun t => (P t : Space d)) u' v' = ENNReal.ofReal L₀ :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hau, huv.le.trans hvb⟩
      ⟨hau.trans huv.le, hvb⟩ huv.le
  have hfinQ : ∀ x ∈ Icc 0 L₀, ∀ y ∈ Icc 0 L₀, B.internal K (Q x, Q y) ≠ ⊤ :=
    fun x hx y hy => s21_subarc_internal_ne_top A B K Q hC hcomp hQgeo.1 hQunit hx hy
  have hfinB : B.internal K (Q 0, Q L₀) ≠ ⊤ :=
    hfinQ 0 ⟨le_rfl, hL₀.le⟩ L₀ ⟨hL₀.le, le_rfl⟩
  set Δ := (C - u) * L₀ with hΔdef
  have hΔ : 0 ≤ Δ := mul_nonneg hCu hL₀.le
  have hnear : C * L₀ - Δ ≤ (B.internal K (Q 0, Q L₀)).toReal := by
    have hu0 : 0 ≤ u * L₀ ∨ u * L₀ < 0 := le_or_gt 0 (u * L₀)
    have hlt : ENNReal.ofReal (u * L₀) < B.internal K (Q 0, Q L₀) := by
      rw [e0, eL, ENNReal.ofReal_mul' hL₀.le]
      rw [hlenuv] at hratio
      exact hratio
    have : u * L₀ ≤ (B.internal K (Q 0, Q L₀)).toReal := by
      rcases hu0 with h0 | h0
      · exact ((ENNReal.ofReal_lt_iff_lt_toReal h0 hfinB).mp hlt).le
      · exact h0.le.trans ENNReal.toReal_nonneg
    have e : C * L₀ - (C - u) * L₀ = u * L₀ := by ring
    rw [hΔdef, e]; exact this
  -- the bad times
  have hBad := badTimes_volume_le_of_unitSpeed A B K Q hC hΔ (by positivity : (0 : ℝ) < C / 2)
    hcomp hQgeo.1 hQunit hnear
  have hAH0 : 0 ≤ AH := by
    by_contra hneg
    push Not at hneg
    have : AH * s < 0 := mul_neg_of_neg_of_pos hneg hs
    linarith
  have ha₀s : 0 < a₀ * s := by
    have h1 : 0 ≤ (C - u) * AH * 10 := by positivity
    have ha₀ : 0 < a₀ := by
      by_contra hle
      push Not at hle
      have : C * a₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le hle
      linarith
    positivity
  have hBad' : volume (s21_badTimes B K Q L₀ hfinQ C (C / 2)) < ENNReal.ofReal (a₀ * s) := by
    refine hBad.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ha₀s).mpr ?_)
    have hΔle : Δ ≤ (C - u) * (AH * s) := mul_le_mul_of_nonneg_left hL₀AH hCu
    have h2 : (C - u) * AH * 10 * s < C * a₀ * s := mul_lt_mul_of_pos_right hbad hs
    rw [div_lt_iff₀ (by positivity)]
    calc 5 * Δ ≤ 5 * ((C - u) * (AH * s)) := by linarith
      _ = (C - u) * AH * 10 * s / 2 := by ring
      _ < C * a₀ * s / 2 := by linarith
      _ = a₀ * s * (C / 2) := by ring
  -- the radius along the middle piece
  have hQc : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L₀) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hρc : ContinuousOn (fun t => cubicalRadius ((Q t : Space d) - 0)) (Icc 0 L₀) :=
    (continuous_cubicalRadius.comp (continuous_sub_right (0 : Space d))).comp_continuousOn hQc
  have hρ0 : cubicalRadius ((Q 0 : Space d) - 0) = R := by rw [e0]; exact hPu
  have hρL : cubicalRadius ((Q L₀ : Space d) - 0) = 2 * R := by rw [eL]; exact hPv
  have hcl (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L₀) :
      A.internal K (Q x, Q y) ≤ ENNReal.ofReal (y - x) :=
    calc A.internal K (Q x, Q y) ≤ A.len (fun t => (Q t : Space d)) x y :=
          A.internal_le_len K ⟨hxy, hQgeo.1.2.mono (Icc_subset_Icc hx hy)⟩
            (fun t _ => (Q t).property)
      _ = ENNReal.ofReal (y - x) :=
          curveLength_of_hasUnitSpeedOn hQunit ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
  -- first band
  have hRβ : ∀ {x y : ℝ}, x < y → x * R < y * R := fun h => mul_lt_mul_of_pos_right h hR
  have ha₁ : cubicalRadius ((Q 0 : Space d) - 0) ≤ β₁ * R := by
    rw [hρ0]; exact le_mul_of_one_le_left hR.le hβ₁
  have hb₁ : β₁' * R ≤ cubicalRadius ((Q L₀ : Space d) - 0) := by
    rw [hρL]; exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  obtain ⟨τ₁, τ₂, h0τ₁, hτ₁₂, hτ₂L, hρτ₁, hρτ₂, hband₁⟩ :=
    s21_band_crossing (f := fun t => cubicalRadius ((Q t : Space d) - 0))
      (c₁ := β₁ * R) (c₂ := β₁' * R) hL₀.le hρc ha₁ (hRβ hβ₁') hb₁
  have hρτ₂' : cubicalRadius ((Q τ₂ : Space d) - 0) = β₁' * R := hρτ₂
  -- second band
  have ha₂ : cubicalRadius ((Q τ₂ : Space d) - 0) ≤ β₂ * R := by
    rw [hρτ₂']; exact (hRβ hβ₁₂).le
  have hb₂ : β₂' * R ≤ cubicalRadius ((Q L₀ : Space d) - 0) := by
    rw [hρL]; exact mul_le_mul_of_nonneg_right hβ₂' hR.le
  obtain ⟨τ₃, τ₄, hτ₂₃, hτ₃₄, hτ₄L, hρτ₃, hρτ₄, hband₂⟩ :=
    s21_band_crossing (f := fun t => cubicalRadius ((Q t : Space d) - 0))
      (c₁ := β₂ * R) (c₂ := β₂' * R) hτ₂L
      (hρc.mono (Icc_subset_Icc (h0τ₁.trans hτ₁₂.le) le_rfl)) ha₂ (hRβ hβ₂) hb₂
  have hρτ₃' : cubicalRadius ((Q τ₃ : Space d) - 0) = β₂ * R := hρτ₃
  have hτ₂₃' : τ₂ < τ₃ := lt_of_le_of_ne hτ₂₃ fun h => by
    rw [h, hρτ₃'] at hρτ₂'
    have := hRβ hβ₁₂
    linarith
  have hlen1 : a₀ * s ≤ τ₂ - τ₁ := by
    have h := (hcross₁ (Q τ₁) (Q τ₂) hρτ₁ hρτ₂).trans
      (hcl τ₁ τ₂ h0τ₁ hτ₁₂.le hτ₂L)
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h
  have hlen2 : a₀ * s ≤ τ₄ - τ₃ := by
    have h := (hcross₂ (Q τ₃) (Q τ₄) hρτ₃ hρτ₄).trans
      (hcl τ₃ τ₄ (h0τ₁.trans (hτ₁₂.le.trans hτ₂₃)) hτ₃₄.le hτ₄L)
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h
  obtain ⟨t₁, t₂, ht₁₂, hb₁, hb₂, ht₁I, ht₂I, hx₁V, hx₂V⟩ :=
    s21_good_contacts_in_bands (fun t => (Q t : Space d))
      (s21_badTimes B K Q L₀ hfinQ C (C / 2)) hτ₂₃'
      (fun t ht => hV₁ _ (hband₁ t ht).1 (hband₁ t ht).2)
      (fun t ht => hV₂ _ (hband₂ t ht).1 (hband₂ t ht).2) hlen1 hlen2 hBad'
  have ht₁0 : 0 ≤ t₁ := h0τ₁.trans ht₁I.1
  have ht₂L : t₂ ≤ L₀ := ht₂I.2.trans hτ₄L
  have hg₁ := s21_goodTime_of_not_bad B K Q hfinQ hb₁
  have hg₂ := s21_goodTime_of_not_bad B K Q hfinQ hb₂
  have ht₁L : t₁ ≤ L₀ := ht₁₂.le.trans ht₂L
  have ht₂0 : 0 ≤ t₂ := ht₁0.trans ht₁₂.le
  have hgeo₁ : S08GeodesicContact A R (AH * s) (Q t₁ : Space d) :=
    s08pa_geodesicContact_of_parent A hab hgeo hunit hcont hlenb hPa hPb (t := t₁ + u')
      ⟨by linarith, by linarith⟩
  have hgeo₂ : S08GeodesicContact A R (AH * s) (Q t₂ : Space d) :=
    s08pa_geodesicContact_of_parent A hab hgeo hunit hcont hlenb hPa hPb (t := t₂ + u')
      ⟨by linarith, by linarith⟩
  obtain ⟨q₁, hq₁, hx₁⟩ := hatt₁ (Q t₁ : Space d)
    ⟨⟨⟨hx₁V, L₀, Q, hQgeo, hQunit, t₁, ⟨ht₁0, ht₁L⟩, hg₁, rfl⟩, hgeo₁⟩,
      L₀, Q, hQgeo, hQunit, hQc, hL₀AH, hρ0, hρL, t₁, ⟨ht₁0, ht₁L⟩, hg₁, rfl⟩
  obtain ⟨q₂, hq₂, hx₂⟩ := hatt₂ (Q t₂ : Space d)
    ⟨⟨⟨hx₂V, L₀, Q, hQgeo, hQunit, t₂, ⟨ht₂0, ht₂L⟩, hg₂, rfl⟩, hgeo₂⟩,
      L₀, Q, hQgeo, hQunit, hQc, hL₀AH, hρ0, hρL, t₂, ⟨ht₂0, ht₂L⟩, hg₂, rfl⟩
  have hδ' : Δ + 4 * (η * s) ≤ δ * s := by
    have hΔle : Δ ≤ (C - u) * (AH * s) := mul_le_mul_of_nonneg_left hL₀AH hCu
    have h2 : ((C - u) * AH + 4 * η) * s ≤ δ * s := mul_le_mul_of_nonneg_right hδ hs.le
    calc Δ + 4 * (η * s) ≤ (C - u) * (AH * s) + 4 * (η * s) := by linarith
      _ = ((C - u) * AH + 4 * η) * s := by ring
      _ ≤ δ * s := h2
  obtain ⟨hLle, hdisp⟩ := s21_endpoint_problem_display A B K Q (S := s) hC hΔ hcomp hQgeo.1
    hQunit hnear hU₁ hU₂ ht₁0 ht₁₂ ht₂L hx₁ hx₂ (mul_nonneg hη hs.le) hδ'
  refine ⟨q₁, hq₁, q₂, hq₂, s21_setDist_lower_of_crossing A B K hsep, ?_, hdisp⟩
  exact hLle.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### §C probes on the retyped class -/

/-- **Probe 2 (degenerate instance) does not fire on the retype**: a one-path good contact at
`R > 0` has a middle piece of positive length, so `L > 0` (the zero-length witness that collapses
`T21R5GeoContact`'s good-time conjunct is excluded: the piece runs from `{ρ = R}` to `{ρ = 2R}`). -/
theorem t2att_midContact_length_pos {d : ℕ} {D E : ExtMetric (Space d)} {R C L : ℝ}
    {V : Set (Space d)} {x : Space d} (hR : 0 < R) (h : T21R5MidContact D E R C L V x) :
    0 < L := by
  obtain ⟨-, ℓ, Q, -, -, -, hℓL, h0, hℓ, t, ht, -, -⟩ := h
  by_contra hL
  have hℓ0 : ℓ = 0 := le_antisymm (hℓL.trans (not_lt.1 hL)) (ht.1.trans ht.2)
  subst hℓ0
  rw [h0] at hℓ
  linarith

/-- **Probe 3 (vacuity) does not fire on the retype**: whenever the consumer's deterministic data
hold (the hypotheses of `t2att_menu_data_of_cappedWitness` except the attachment, with
`V_i ⊆ U_i`), a capped witness yields a one-path good contact in **each** collar. (Run the
consumer's menu-data lemma with the contact classes themselves as menus: every contact attaches to
itself at cost `0`.) -/
theorem t2att_midContact_of_cappedWitness {d : ℕ} (A B : ExtMetric (Space d))
    {R C u s AH a₀ ℓ₀ η δ β₁ β₁' β₂ β₂' : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hs : 0 < s) (huC : u ≤ C)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hη : 0 ≤ η) (hbad : (C - u) * AH * 10 < C * a₀) (hδ : (C - u) * AH + 4 * η ≤ δ)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hVU₁ : V₁ ⊆ U₁) (hVU₂ : V₂ ⊆ U₂)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hcross₁ : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - 0) = β₁ * R → cubicalRadius ((y : Space d) - 0) = β₁' * R →
        ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y))
    (hcross₂ : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - 0) = β₂ * R → cubicalRadius ((y : Space d) - 0) = β₂' * R →
        ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y))
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₂, ENNReal.ofReal (ℓ₀ * s) ≤
      LQGMetric.MetricGeometry.internalEDist (A.pt '' cappedConstraint 0 R) (A.pt x) (A.pt y))
    (hW : CappedWitness A B 0 R u s AH) :
    (∃ x, T21R5MidContact A B R C (AH * s) V₁ x) ∧ (∃ x, T21R5MidContact A B R C (AH * s) V₂ x) := by
  have hself : ∀ {V U : Set (Space d)}, V ⊆ U →
      T21R5MidAttachment A B R C (AH * s) (η * s) V U {x | T21R5MidContact A B R C (AH * s) V x} := by
    intro V U hVU x hx
    refine ⟨x, hx, hx.1.1.1, ?_⟩
    have hmem : B.pt x ∈ B.pt '' U := ⟨x, hVU hx.1.1.1, rfl⟩
    rw [internalEDist_self hmem]
    exact zero_le
  obtain ⟨q₁, hq₁, q₂, hq₂, -⟩ := t2att_menu_data_of_cappedWitness A B hR hC hs huC hβ₁ hβ₁'
    hβ₁₂ hβ₂ hβ₂' hη hbad hδ hV₁ hV₂ hU₁ hU₂ hcomp hcross₁ hcross₂ hsep (hself hVU₁) (hself hVU₂) hW
  exact ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩

/-- `t21r5r3_visited_event_shell` with the retyped attachment (`T21R5MenuInput` at
`T21R5MidContact`) on the **near-maximal event** `T21R5cShellNM` (T21-R5c): the
endpoint data's comparison, cap and (13.25) are kept, exactly as in `t21r5c_visited_event_shell`;
the attachment stays at two-sided good contacts (`T21R5GeoContact`, cost `A_H S`). -/
theorem t2att_visited_event_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) S)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hmenu₁ : T21R5MenuInput P (fun ω => (E ω).toExtMetric) U₁ S
      (fun ω x => T21R5MidContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * S ω)
        V₁ x))
    (hmenu₂ : T21R5MenuInput P (fun ω => (E ω).toExtMetric) U₂ S
      (fun ω x => T21R5MidContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * S ω)
        V₂ x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ ρm K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < ℓ₀ ∧ 0 < ρm ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
      ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ ∧
        ∀ (Work : Ω → Space d → ℤ → Prop) (J : Set ℤ),
          {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm} ∪
            {ω | T21R5cShellNM (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C (S ω) (δ / 16) δ ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  -- the crossing part first (fixes `a₀`, `ℓ₀` before `δ`)
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := t21r5_menu_crossing_prob P (fun ω => (D ω).toExtMetric)
    (fun ω => (E ω).toExtMetric) S (fun ω => (hS ω).le) hR hC hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ
    hV₂γ hshell hcomp (q := ρ / 12) (by positivity)
  -- the middle shell `{r₁ ≤ ρ ≤ r₂}` and its crossing quantile (repair 2)
  set r₁ := γ₁ * R + (γ₂ * R - γ₁ * R) / 4 with hr₁
  set r₂ := γ₂ * R - (γ₂ * R - γ₁ * R) / 4 with hr₂
  have hγR : γ₁ * R < γ₂ * R := mul_lt_mul_of_pos_right hγ hR
  have hγ₁R : 0 < γ₁ * R := mul_pos hγ₁ hR
  have hr : r₁ < r₂ := by linarith
  obtain ⟨b₄, hb₄, h₄⟩ := hshell (ρ / 4) (by positivity) r₁ r₂ (by linarith) hr
  set ℓ₁ := b₄ / C with hℓ₁
  have hℓ₁0 : 0 < ℓ₁ := by positivity
  set ρm := (γ₂ - γ₁) / 16 with hρm
  have hρm0 : 0 < ρm := by rw [hρm]; linarith
  have hρmR : 2 * ρm * R = (γ₂ * R - γ₁ * R) / 8 := by rw [hρm]; ring
  have hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρm * R < r₁ := by
    intro x hx; have := hV₁γ x hx; rw [hρmR]; linarith
  have hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρm * R < cubicalRadius (x - 0) := by
    intro x hx; have := hV₂γ x hx; rw [hρmR]; linarith
  have hρR : 0 ≤ ρm * R := by positivity
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := hmenu₁ (ρ / 4) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := hmenu₂ (ρ / 4) (by positivity)
  refine ⟨min ℓ₀ (2 * ℓ₁), ρm, K₁, Cm₁, K₂, Cm₂, min (16 * min δ₁ δ₂) (C * ℓ₁ / 320),
    lt_min hℓ₀ (by positivity), hρm0, lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < 16 * min δ₁ δ₂ := hδ.2.trans_le (min_le_left _ _)
  have hδb : δ < C * ℓ₁ / 320 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ / 16 < min δ₁ δ₂ := by linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu1, hu2, hbad, hδu⟩ := s21_menu_threshold (η := δ / 16) (δ := δ) hC hAH ha₀
    (by linarith)
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
    β₁ β₁' β₂ β₂' V₁ V₂}
  set A₁ := {ω | ¬ ∀ x, T21R5MidContact (D ω).toExtMetric (E ω).toExtMetric
    R C (AH * S ω) V₁ x → ∃ v ∈ W₁, RationalAccess (E ω).toExtMetric U₁ x v (δ / 16 * S ω)}
  set A₂ := {ω | ¬ ∀ x, T21R5MidContact (D ω).toExtMetric (E ω).toExtMetric
    R C (AH * S ω) V₂ x → ∃ v ∈ W₂, RationalAccess (E ω).toExtMetric U₂ x v (δ / 16 * S ω)}
  set F₄ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - 0) ∧
    (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω)} with hF₄
  refine ⟨W₁, W₂, hW₁, hW₂, u, Bc ∪ (A₁ ∪ A₂) ∪ F₄, hu1, hu2, ?_, ?_⟩
  · calc P (Bc ∪ (A₁ ∪ A₂) ∪ F₄) ≤ P Bc + (P A₁ + P A₂) + P F₄ :=
          (measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))) le_rfl)
      _ ≤ ENNReal.ofReal (3 * (ρ / 12)) + (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4)) +
            ENNReal.ofReal (ρ / 4) :=
          add_le_add (add_le_add hprob (add_le_add hP₁ hP₂)) h₄
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · intro Work J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂) ∪ F₄
    · exact Or.inl (Or.inl hb)
    by_cases hv : T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm
    swap
    · exact Or.inl (Or.inr hv)
    right
    simp only [mem_union, not_or] at hb
    obtain ⟨⟨hcω, h₁, h₂⟩, h₄ω⟩ := hb
    have hcr : S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
        β₁ β₁' β₂ β₂' V₁ V₂ := by
      by_contra h; exact hcω h
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcr
    have hat₁ := t2att_midAttachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      R C (AH * S ω) (δ / 16 * S ω) V₁ U₁ W₁ (by by_contra h; exact h₁ h)
    have hat₂ := t2att_midAttachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      R C (AH * S ω) (δ / 16 * S ω) V₂ U₂ W₂ (by by_contra h; exact h₂ h)
    have hdata := t2att_menu_data_of_cappedWitness (D ω).toExtMetric (E ω).toExtMetric hR hC
      (hS ω) hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' (by positivity) hbad hδu hV₁ hV₂ hU₁ hU₂ hc1 hc2 hc3
      hc4 hat₁ hat₂ hω
    have hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
        ENNReal.ofReal (ℓ₁ * S ω) ≤ (D ω).toExtMetric (x, y) := by
      intro x y hx hy
      have hE : ¬ (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω) :=
        fun hlt => h₄ω ⟨x, y, hx, hy, hlt⟩
      calc ENNReal.ofReal (ℓ₁ * S ω) = ENNReal.ofReal (b₄ * S ω / C) := by
            rw [hℓ₁, div_mul_eq_mul_div]
        _ ≤ (D ω).toExtMetric (x, y) := s21_lower_of_comparison hC (not_lt.mp hE) (hc1 x y)
    obtain ⟨q₁, hq₁, q₂, hq₂, hlo, hup, hdisp⟩ := hdata
    exact ⟨q₁, hq₁, q₂, hq₂, hc1, hup, hdisp,
      t21r5_visited_mass_of_menu_endpoint_shell (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω)
      J hC (hS ω) hAH hℓ₀ hδ0.le (by linarith) (min_le_left _ _) (min_le_right _ _) hr hρR
      hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hV₁r hV₂r hcross hc1
      ⟨q₁, Set.mem_singleton q₁, q₂, Set.mem_singleton q₂, hlo, hup, hdisp⟩ hv⟩

/-- `t21r5r3_transfer_fields_shell` with the retyped attachment; on the near-maximal event `T21R5cShellNM` (error `δ = ε^b`;
T21-R5c's `t21r5c_transfer_fields_shell`), with the attachment at two-sided good contacts and the
working-label field at the radius `R` only. -/
theorem t2att_transfer_fields_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH) (hS : ∀ ω, 0 < Sfun R ω)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hmenu₁ : T21R5MenuInput P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => T21R5MidContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * Sfun R ω)
        V₁ x))
    (hmenu₂ : T21R5MenuInput P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => T21R5MidContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * Sfun R ω)
        V₂ x))
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    {p₀ b : ℝ} (hp₀ : 0 < p₀) (hb : 1 ≤ b) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin d → ℚ)) (u : ℝ → ℝ),
      0 < εMax ∧ 0 < ℓ₀ ∧ 0 < ρm ∧
      (∀ ε ∈ Ioo 0 εMax,
        (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost) ∧ C / 2 ≤ u ε ∧ u ε < C) ∧
      ∀ (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ), T21R5DenseWorkingAt P Work G R →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁,
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
          ∃ B : Set Ω, P.real B ≤ p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R (u ε) (Sfun R ω) AH} ⊆
              B ∪
            {ω | T21R5cShellNM (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) (ε ^ b) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))} := by
  obtain ⟨ℓ₀, ρm, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hρm, hδ₀, hmain⟩ := t2att_visited_event_shell P D E
    (Sfun R) hS
    sLoc hR hC hAH hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K
    hU₁ hU₂ hshell hcomp hmenu₁ hmenu₂ (ρ := p₀ / 4) (by positivity)
  choose! W₁ W₂ hW₁ hW₂ u bad hu1 hu2 hbad hincl using hmain
  set εMax := min (1 / 2) δ₀ with hεMax
  have hεMax0 : 0 < εMax := lt_min (by norm_num) hδ₀
  have hδε : ∀ ε ∈ Ioo 0 εMax, ε ^ b ∈ Ioo 0 δ₀ := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (by norm_num))
    have hεb : ε ^ b ≤ ε := by
      calc ε ^ b ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hb
        _ = ε := Real.rpow_one ε
    exact ⟨Real.rpow_pos_of_pos hε0 _, hεb.trans_lt (hε.2.trans_le (min_le_right _ _))⟩
  refine ⟨εMax, |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂), b * (K₁ + K₂), ℓ₀, ρm, fun ε => W₁ (ε ^ b),
    fun ε => W₂ (ε ^ b), fun ε => u (ε ^ b), hεMax0, hℓ₀, hρm, fun ε hε => ?_, ?_⟩
  · have hε0 : 0 < ε := hε.1
    have hδ := hδε ε hε
    refine ⟨?_, hu1 _ hδ, hu2 _ hδ⟩
    have hc1 := hW₁ _ hδ
    have hc2 := hW₂ _ hδ
    have hpow : ∀ K : ℝ, (ε ^ b / 16) ^ (-K) = 16 ^ K * ε ^ (-(b * K)) := by
      intro K
      rw [Real.div_rpow (Real.rpow_pos_of_pos hε0 _).le (by norm_num), ← Real.rpow_mul hε0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_eq_mul_inv, inv_inv, mul_comm]
      ring_nf
    rw [Finset.card_product]
    push_cast
    rw [hpow] at hc1 hc2
    have hb1 : ((W₁ (ε ^ b)).card : ℝ) ≤ |Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁))) :=
      hc1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hb2 : ((W₂ (ε ^ b)).card : ℝ) ≤ |Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂))) :=
      hc2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc ((W₁ (ε ^ b)).card : ℝ) * ((W₂ (ε ^ b)).card : ℝ)
        ≤ (|Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁)))) * (|Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂)))) :=
          mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)
      _ = |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂) * ε ^ (-(b * (K₁ + K₂))) := by
          rw [Real.rpow_add (by norm_num), show -(b * (K₁ + K₂)) = -(b * K₁) + -(b * K₂) by ring,
            Real.rpow_add hε0]
          ring
  · intro Work G hdense
    obtain ⟨Cw, aw, Cs, as, haw, has, henv⟩ := t21r5r2_env_shell_dense P
      (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric) sLoc Sfun Work G hAH hC hκc
      hratio hR hdense hcan hAH hρm
    set Cw' := max Cw 1 with hCw'
    set Cs' := max Cs 1 with hCs'
    have hCw'0 : 0 < Cw' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hCs'0 : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set N := max 0 (max (4 * Real.log (4 * Cw' / p₀) / aw) (Real.log (4 * Cs' / p₀) / as))
      with hN
    have hN0 : 0 ≤ N := le_max_left _ _
    set η₀ := min (1 / 64) (min (2 * ρm) ((64 : ℝ) ^ (-(N + 1)))) with hη₀
    have hη₀pos : 0 < η₀ :=
      lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
    refine ⟨min εMax η₀, lt_min hεMax0 hη₀pos, fun ε hε J hJW hJG hJcard => ?_⟩
    have hεM : ε ∈ Ioo 0 εMax := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hδ := hδε ε hεM
    have hη0 : 0 < ε := hε.1
    have hηη₀ : ε < η₀ := hε.2.trans_le (min_le_right _ _)
    have hη64 : ε < 1 / 64 := hηη₀.trans_le (min_le_left _ _)
    have hηρ : ε < 2 * ρm := hηη₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hηN : ε < (64 : ℝ) ^ (-(N + 1)) :=
      hηη₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmall : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R, (64 : ℝ) ^ j / 2 ≤ ρm * R := by
      intro j hj
      have hup : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have : ε * R ≤ 2 * ρm * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
      linarith
    have hbad' := henv ε hη0 hη64 hsmall J hJW hJG hJcard
    set Bad' := {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
      (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * Sfun R ω) ρm} with hBad'
    have hWlong : N < ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) :=
      scaleWin_long hη0 hη64 hR hηN
    have hJlong : N / 4 < (J.ncard : ℝ) := by linarith
    have hw : Cw * Real.exp (-aw * J.ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cw' / p₀) ≤ aw * J.ncard := by
        have : 4 * Real.log (4 * Cw' / p₀) / aw ≤ N := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ haw] at this
        nlinarith
      have e2 : Real.exp (-aw * J.ncard) ≤ p₀ / (4 * Cw') := by
        rw [show p₀ / (4 * Cw') = Real.exp (-Real.log (4 * Cw' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cw * Real.exp (-aw * J.ncard) ≤ Cw' * Real.exp (-aw * J.ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cw' * (p₀ / (4 * Cw')) := mul_le_mul_of_nonneg_left e2 hCw'0.le
        _ = p₀ / 4 := by field_simp
    have hs : Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cs' / p₀) ≤ as * (HigherDimLQGMetric.scaleWin ε R).ncard := by
        have : Real.log (4 * Cs' / p₀) / as ≤ N := (le_max_right _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ has] at this
        nlinarith
      have e2 : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / (4 * Cs') := by
        rw [show p₀ / (4 * Cs') = Real.exp (-Real.log (4 * Cs' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)
          ≤ Cs' * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cs' * (p₀ / (4 * Cs')) := mul_le_mul_of_nonneg_left e2 hCs'0.le
        _ = p₀ / 4 := by field_simp
    refine ⟨bad (ε ^ b) ∪ Bad', ?_, fun ω hω => ?_⟩
    · have h1 : P (bad (ε ^ b) ∪ Bad') ≤ ENNReal.ofReal p₀ := by
        calc P (bad (ε ^ b) ∪ Bad') ≤ P (bad (ε ^ b)) + P Bad' := measure_union_le _ _
          _ ≤ ENNReal.ofReal (p₀ / 4) + (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) :=
              add_le_add (hbad _ hδ) (hbad'.trans (add_le_add
                (ENNReal.ofReal_le_ofReal hw) (ENNReal.ofReal_le_ofReal hs)))
          _ ≤ ENNReal.ofReal p₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.toReal_le_of_le_ofReal hp₀.le h1
    · rcases hincl _ hδ Work J hω with (hb | hv) | hd
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hd

open Classical in
/-- **The tail of `T21R5InputR3`** (SV-21.9's working labels and SV-21.10–.17, verbatim from
`T21R5InputR3` once the collars `V_i`, buffers `U_i` and the constants `κ, lam, bexp` are fixed): the
part of field 3's transfer-count bundle that T2 does not touch (T3's working field and environment,
T4's steps). -/
def T21R5R3Tail (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (κ lam a bexp : ℝ) : Prop :=
  ∀ (ℓ₀ ρm Ecost : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
    ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
      0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
      (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ j / 4))) ∧
      (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
        {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
          ENNReal.ofReal ηU) ∧
      ∃ (r k : ℕ)
        (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
        (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
        (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
        0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α) ∧
        Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
        -- SV-21.10–.13: the output map on the full bin data (T21-R5c, (13.25) on hand)
        (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
          e ∈ W₁ ε ×ˢ W₂ ε →
          b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
          V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
          T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
            (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V →
          ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
            out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
        -- SV-21.17: null-measurability of the output events
        (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
        -- SV-21.17: invariance of the output events under the pinning constant
        (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
            (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
              addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
        -- SV-21.17: Cameron–Martin bound of the counting shifts
        (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
        -- SV-21.14–.16: the shifted count
        (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ((((s21BinUniverse p.d b).powersetCard m).filter
              (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
            K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **The retyped bundle `T21R5InputR3A`** (T2): `T21R5InputR3` with its two attachment conjuncts
replaced by the retyped conjunct — polynomial `Ecan`-menus (`T21R5MenuInput`, the form the consumer
uses) for the **one-path** good contacts (`T21R5MidContact`, good time on the middle piece) — and
its tail named `T21R5R3Tail`. `t21r5r3a_of_inputR3`: R3 gives R3A (R3A asks less). -/
def T21R5InputR3A (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- T2: polynomial `Ecan`-menus for the one-path two-sided good contacts of each collar
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₁ x) ∧
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₂ x) ∧
    T21R5R3Tail p Ecan Dcomp C AH V₁ V₂ U₁ U₂ κ lam a bexp

/-- **T2: `S21TransferCountData` in IF-15's consumer form from the retyped bundle `T21R5InputR3A`**, for
every `p_* > 0`, from the strength of the canonical rule (shell quantile,
`t21r5a_shellZero_strong`), the comparison `E ≤ C D`, SV-21.3's canonical density (`hcan`) and the
retyped bundle `T21R5InputR3` (same binders as `t21r5_transferCountDataR2`). -/
theorem t21r5_transferCountDataR3A (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR3A p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hQ : 0 ≤ Q p := hE.1.le
  have hshell := t21r5a_shellZero_strong p hE
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, hsteps⟩ := hin
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t2att_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  obtain ⟨εU, hεU, henvU⟩ := henv (pStar / 16) (by positivity)
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 16)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρm hAH
  set εV := min εS εU with hεV
  have hεV0 : 0 < εV := lt_min hεS hεU
  set εM := min ε₁ (min ε₄ (min εV (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεV0 (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hSV : ∀ ε ∈ Ioo 0 εM, ε < εV := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_left _ _)⟩
  have hU' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εU := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_right _ _)⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  exact t21r5r3_transferCountData_assembled p hQ Dcomp Ecan Work W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    (fun ε => ε ^ bexp)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by linarith : pStar / 8 + pStar / 16 + pStar / 16 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0 hα1 hK hκ₂
    hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      exact ⟨hu1, hu2, hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd⟩)
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε => henvU ε (hU' ε hε)) hgrid
    (fun ε hε g e b V he hb hV h2k hd => hmap ε (hS' ε hε) g e b V he hb hV h2k hd) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)



/-- **R3A asks less than R3**: `T21R5InputR3` gives `T21R5InputR3A` (each attachment conjunct by
`t2att_midMenu_of_target`; the tail verbatim). -/
theorem t21r5r3a_of_inputR3 {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR3 p Ecan Dcomp C AH) : T21R5InputR3A p Ecan Dcomp C AH := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, hsteps⟩ := h
  exact ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, t2att_midMenu_of_target p Ecan Dcomp C AH hV₁K hatt₁,
    t2att_midMenu_of_target p Ecan Dcomp C AH hV₂K hatt₂, hsteps⟩


/-- **R3A asks less than R2** (`t21r5r3_of_inputR2`, then `t21r5r3a_of_inputR3`). -/
theorem t21r5r3a_of_inputR2 {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR2 p Ecan Dcomp C AH) : T21R5InputR3A p Ecan Dcomp C AH :=
  t21r5r3a_of_inputR3 (t21r5r3_of_inputR2 h)

/-- **Monotonicity (§C.2)**: a refutation of `T21R5InputR3A` refutes `T21R5InputR3` (and R2), so
R3's and R2's non-refutation results (`S21/T21R5R3NotRefuted.lean`, `t21r5r2_*`) carry over. -/
theorem t21r5r3a_not_R3_of_not_R3A {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : ¬ T21R5InputR3A p Ecan Dcomp C AH) : ¬ T21R5InputR3 p Ecan Dcomp C AH :=
  fun h3 => h (t21r5r3a_of_inputR3 h3)

/-! ### Localizing the access to collar bands

The paper's buffers satisfy `V_i ⊂ U_i ⋐ K°`, and the counting supports avoid `U_1 ∪ U_2`
(text 5019–5038); this is what makes the endpoint sets invariant under the counting shifts (T4d).
T1's vertex attachment only gives access inside `K_{0,1}`. An access path cheaper than the
`Ecan`-crossing of the two shells bounding a band around the collar never leaves the band, so the
`K`-access is a band access once the crossing is not small (`t21r5a_shellZero_strong`). -/

/-- **A path cheaper than the escape cost stays in `Y`**: if every point of `Z` at distance `< c`
from `x` lies in `Y ⊆ Z`, a `Z`-internal distance `< c` from `x` is the `Y`-internal one. -/
theorem t2att_internalEDist_localize {X : Type*} [PseudoEMetricSpace X] {Y Z : Set X} {x y : X}
    {c : ℝ≥0∞} (hYZ : Y ⊆ Z) (hesc : ∀ z ∈ Z, edist x z < c → z ∈ Y)
    (hlt : internalEDist Z x y < c) : internalEDist Y x y = internalEDist Z x y := by
  refine le_antisymm ?_ (internalEDist_anti hYZ x y)
  by_contra hcon
  rw [not_le] at hcon
  have hb : internalEDist Z x y < min c (internalEDist Y x y) := lt_min hlt hcon
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hb
  have hγY : ∀ t, γ.1 t ∈ Y := by
    intro t
    refine hesc _ (γ.2 t) ?_
    have e1 := edist_le_curveLength γ.1.extend t.2.1
    have e2 := curveLength_mono γ.1.extend (le_refl (0 : ℝ)) t.2.2
    rw [Path.extend_zero, Path.extend_extends'] at e1
    exact (e1.trans e2).trans_lt (hγ.trans_le (min_le_left _ _))
  exact absurd ((internalEDist_le_pathLength γ.1 hγY).trans_lt (hγ.trans_le (min_le_right _ _)))
    (lt_irrefl _)

/-- **`PointAccess` in `K` below the escape cost is `PointAccess` in `U`.** -/
theorem t2att_pointAccess_localize {d : ℕ} {A : ExtMetric (Space d)} {K U : Set (Space d)}
    (hUK : U ⊆ K) {x q : Space d} {c m : ℝ} (hxU : x ∈ U)
    (hesc : ∀ z ∈ K, A (x, z) < ENNReal.ofReal c → z ∈ U) (hmc : m < c) (hc : 0 < c)
    (h : PointAccess A K x q m) : PointAccess A U x q m := by
  obtain ⟨hxK, hqK, hint⟩ := h
  have hlt : A.internal K (⟨x, hxK⟩, ⟨q, hqK⟩) < ENNReal.ofReal c :=
    hint.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hc).2 hmc)
  have hqU : q ∈ U := hesc q hqK ((A.le_internal K (⟨x, hxK⟩, ⟨q, hqK⟩)).trans_lt hlt)
  refine ⟨hxU, hqU, ?_⟩
  have hesc' : ∀ z ∈ A.pt '' K, edist (A.pt x) z < ENNReal.ofReal c → z ∈ A.pt '' U := by
    rintro _ ⟨w, hw, rfl⟩ hw'
    exact ⟨w, hesc w hw (by simpa only [ExtMetric.edist_pt] using hw'), rfl⟩
  have key := t2att_internalEDist_localize (image_mono hUK) hesc' hlt
  show internalEDist (A.pt '' U) (A.pt x) (A.pt q) ≤ ENNReal.ofReal m
  rw [key]
  exact hint

/-- **Menus with access in `K` give menus with access in `U`** when the contacts lie in `U` and,
outside small probability, nothing within `c·s` of a contact leaves `U`. -/
theorem t2att_menuInput_localize {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ExtMetric (Space d)} {K U : Set (Space d)} {s : Ω → ℝ} (hs : ∀ ω, 0 < s ω)
    {Contact : Ω → Space d → Prop} (hUK : U ⊆ K) (hCU : ∀ ω x, Contact ω x → x ∈ U)
    (hesc : ∀ ζ : ℝ, 0 < ζ → ∃ c : ℝ, 0 < c ∧
      P {ω | ¬ ∀ x, Contact ω x → ∀ z ∈ K, A ω (x, z) < ENNReal.ofReal (c * s ω) → z ∈ U} ≤
        ENNReal.ofReal ζ)
    (h : T21R5MenuInput P A K s Contact) : T21R5MenuInput P A U s Contact := by
  intro ζ hζ
  obtain ⟨K₀, Cm, δ₀, hδ₀, hδ₀1, hmain⟩ := h (ζ / 2) (by positivity)
  obtain ⟨c, hc, hP⟩ := hesc (ζ / 2) (by positivity)
  refine ⟨K₀, Cm, min δ₀ c, lt_min hδ₀ hc, (min_le_left _ _).trans_lt hδ₀1, fun δ hδ => ?_⟩
  obtain ⟨V, hVcard, hVP⟩ := hmain δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδc : δ < c := hδ.2.trans_le (min_le_right _ _)
  refine ⟨V, hVcard, ?_⟩
  have hsub : {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)} ⊆
      {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) K x v (δ * s ω)} ∪
      {ω | ¬ ∀ x, Contact ω x → ∀ z ∈ K, A ω (x, z) < ENNReal.ofReal (c * s ω) → z ∈ U} := by
    intro ω hω
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨h1, h2⟩ := hn
    apply hω
    intro x hx
    obtain ⟨v, hv, hacc⟩ := h1 x hx
    exact ⟨v, hv, t2att_pointAccess_localize hUK (hCU ω x hx) (h2 x hx)
      (mul_lt_mul_of_pos_right hδc (hs ω)) (mul_pos hc (hs ω)) hacc⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ζ / 2) + ENNReal.ofReal (ζ / 2) := add_le_add hVP hP
    _ = ENNReal.ofReal ζ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- The closed cubical band `{a ≤ ρ ≤ b}` around `0`. -/
def t2attBand (d : ℕ) (a b : ℝ) : Set (Space d) :=
  {x | a ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ b}

/-- **Escape from a band costs a shell crossing**: if the contacts lie in `{β ≤ ρ ≤ β'}` and
`0 < a < β ≤ β' < b`, then outside small probability nothing within `c·s` of a contact leaves
`{a ≤ ρ ≤ b}` (the two shells `{a ≤ ρ ≤ β}`, `{β' ≤ ρ ≤ b}` of `T21R5ShellCrossingAtZero`). -/
theorem t2att_band_escape {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ExtMetric (Space d)} {s : Ω → ℝ} (hs : ∀ ω, 0 ≤ s ω)
    (hshell : T21R5ShellCrossingAtZero P A s) {a β β' b : ℝ} (ha : 0 < a) (haβ : a < β)
    (hββ' : β ≤ β') (hβ'b : β' < b) {Contact : Ω → Space d → Prop}
    (hCV : ∀ ω x, Contact ω x → x ∈ t2attBand d β β') (K : Set (Space d)) :
    ∀ ζ : ℝ, 0 < ζ → ∃ c : ℝ, 0 < c ∧
      P {ω | ¬ ∀ x, Contact ω x → ∀ z ∈ K, A ω (x, z) < ENNReal.ofReal (c * s ω) →
        z ∈ t2attBand d a b} ≤ ENNReal.ofReal ζ := by
  intro ζ hζ
  obtain ⟨c₁, hc₁, h₁⟩ := hshell (ζ / 2) (by positivity) a β ha haβ
  obtain ⟨c₂, hc₂, h₂⟩ := hshell (ζ / 2) (by positivity) β' b (by linarith) hβ'b
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  have hsub : {ω | ¬ ∀ x, Contact ω x → ∀ z ∈ K, A ω (x, z) < ENNReal.ofReal (min c₁ c₂ * s ω) →
        z ∈ t2attBand d a b} ⊆
      {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ a ∧ β ≤ cubicalRadius (y - 0) ∧
        A ω (x, y) < ENNReal.ofReal (c₁ * s ω)} ∪
      {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ β' ∧ b ≤ cubicalRadius (y - 0) ∧
        A ω (x, y) < ENNReal.ofReal (c₂ * s ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall] at hω
    obtain ⟨x, hx, z, -, hlt, hzU⟩ := hω
    have hxB := hCV ω x hx
    have hm₁ : ENNReal.ofReal (min c₁ c₂ * s ω) ≤ ENNReal.ofReal (c₁ * s ω) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (hs ω))
    have hm₂ : ENNReal.ofReal (min c₁ c₂ * s ω) ≤ ENNReal.ofReal (c₂ * s ω) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (hs ω))
    by_cases hz1 : a ≤ cubicalRadius (z - 0)
    · have hz2 : b < cubicalRadius (z - 0) := by
        by_contra hz2
        exact hzU ⟨hz1, not_lt.1 hz2⟩
      exact Or.inr ⟨x, z, hxB.2, hz2.le, hlt.trans_le hm₂⟩
    · refine Or.inl ⟨z, x, (not_le.1 hz1).le, hxB.1, ?_⟩
      rw [(A ω).comm z x]
      exact hlt.trans_le hm₁
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ζ / 2) + ENNReal.ofReal (ζ / 2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal ζ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- A closed cubical band inside `K_{0,1}` is compact. -/
theorem t2att_band_isCompact {d : ℕ} {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : b ≤ 4) :
    IsCompact (t2attBand d a b) := by
  have hc : Continuous fun x : Space d => cubicalRadius (x - 0) := by
    unfold cubicalRadius
    fun_prop
  have hcl : IsClosed (t2attBand d a b) :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  refine (isCompact_cappedConstraint (0 : Space d) 1).of_isClosed_subset hcl ?_
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **The band form of the retyped conjunct** from T1 (`t2att_midMenuInput`), the shell crossing
of the strong canonical rule and the band escape: for collars `{β ≤ ρ ≤ β'}` inside the access
range `[65/64, 127/64]` and a buffer band `{a ≤ ρ ≤ b}` with `1/4 ≤ a < β`, `β' < b ≤ 4`. -/
theorem t2att_midMenuInput_band (p : Parameters) {Ecan Dcomp : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {a β β' b : ℝ} (ha : 1 / 4 ≤ a) (haβ : a < β) (hβ : 65 / 64 ≤ β) (hββ' : β ≤ β')
    (hβ' : β' ≤ 127 / 64) (hβ'b : β' < b) (hb : b ≤ 4) :
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) (t2attBand p.d a b)
      (s21Unit p 1 0) (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) (t2attBand p.d β β') x) := by
  have hCV : ∀ (ω : Distribution p.d) x, T21R5MidContact (Dcomp ω).toExtMetric
      (Ecan ω).toExtMetric 1 C (AH * s21Unit p 1 0 ω) (t2attBand p.d β β') x →
      x ∈ t2attBand p.d β β' := fun ω x hx => hx.1.1.1
  refine t2att_menuInput_localize (K := cappedConstraint (0 : Space p.d) 1)
    (fun ω => s21Unit_pos p one_pos 0 ω) ?_ ?_ ?_ ?_
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro ω x hx
    have h := hCV ω x hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact t2att_band_escape (fun ω => (s21Unit_pos p one_pos 0 ω).le)
      (t21r5a_shellZero_strong p hE) (by linarith) haβ hββ' hβ'b hCV _
  · exact t2att_midMenuInput p hE.1 hcan hE.2.1 hC hcomp
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- Menus with access in `U` give menus with access in any `U' ⊇ U` (the internal metric of a
larger set is smaller, `ExtMetric.internal_anti`). -/
theorem t2att_menuInput_mono_U {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ExtMetric (Space d)} {U U' : Set (Space d)} {s : Ω → ℝ}
    {Contact : Ω → Space d → Prop} (hUU' : U ⊆ U') (h : T21R5MenuInput P A U s Contact) :
    T21R5MenuInput P A U' s Contact := by
  intro ζ hζ
  obtain ⟨K₀, Cm, δ₀, hδ₀, hδ₀1, hmain⟩ := h ζ hζ
  refine ⟨K₀, Cm, δ₀, hδ₀, hδ₀1, fun δ hδ => ?_⟩
  obtain ⟨V, hVcard, hVP⟩ := hmain δ hδ
  refine ⟨V, hVcard, (measure_mono ?_).trans hVP⟩
  intro ω hω hcon
  apply hω
  intro x hx
  obtain ⟨v, hv, hxU, hvU, hacc⟩ := hcon x hx
  exact ⟨v, hv, hUU' hxU, hUU' hvU,
    ((A ω).internal_anti hUU' ⟨x, hxU⟩ ⟨HigherDimLFPP.ratPt v, hvU⟩).trans hacc⟩

/-- **The retyped conjunct at any collar inside a band and any buffer containing the buffer band**
(the paper's rational polycubical collars `V_i` and buffers `U_i`, text 5019–5020): if
`V ⊆ {β ≤ ρ ≤ β'}` with `65/64 ≤ β ≤ β' ≤ 127/64` and `{a ≤ ρ ≤ b} ⊆ U` with `1/4 ≤ a < β`,
`β' < b ≤ 4`. -/
theorem t2att_midMenuInput_general (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {a β β' b : ℝ} (ha : 1 / 4 ≤ a) (haβ : a < β) (hβ : 65 / 64 ≤ β) (hββ' : β ≤ β')
    (hβ' : β' ≤ 127 / 64) (hβ'b : β' < b) (hb : b ≤ 4) {V U : Set (Space p.d)}
    (hV : V ⊆ t2attBand p.d β β') (hU : t2attBand p.d a b ⊆ U) :
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V x) := by
  refine t2att_menuInput_mono_U hU (t2att_menuInput_mono ?_
    (t2att_midMenuInput_band p hcan hE hC hcomp (AH := AH) ha haβ hβ hββ' hβ' hβ'b hb))
  rintro ω x ⟨⟨⟨hxV, hgc⟩, hgeo⟩, hrest⟩
  exact ⟨⟨⟨hV hxV, hgc⟩, hgeo⟩, hrest⟩

/-! ### T2's collars and the discharge of the attachment conjuncts -/

/-- T2's inner collar `{9/8 ≤ ρ ≤ 11/8}`. -/
abbrev t2attV₁ (d : ℕ) : Set (Space d) := t2attBand d (9 / 8) (11 / 8)

/-- T2's outer collar `{13/8 ≤ ρ ≤ 15/8}`. -/
abbrev t2attV₂ (d : ℕ) : Set (Space d) := t2attBand d (13 / 8) (15 / 8)

/-- T2's inner buffer `{17/16 ≤ ρ ≤ 23/16} ⋐ K°_{0,1}`. -/
abbrev t2attU₁ (d : ℕ) : Set (Space d) := t2attBand d (17 / 16) (23 / 16)

/-- T2's outer buffer `{25/16 ≤ ρ ≤ 31/16} ⋐ K°_{0,1}`; the gap `(23/16, 25/16)` between the
buffers holds the middle shell `[γ₁, γ₂] = [23/16, 25/16]`'s interior. -/
abbrev t2attU₂ (d : ℕ) : Set (Space d) := t2attBand d (25 / 16) (31 / 16)

/-- **T2 discharges both attachment conjuncts of `T21R5InputR3A` at any band collars**: collars
`V_i = {β_i ≤ ρ ≤ β_i'}` inside the access range `65/64 ≤ β₁ < β₁' ≤ γ₁ < γ₂ ≤ β₂ < β₂' ≤ 127/64`
and buffer bands `U_i = {a_i ≤ ρ ≤ b_i}` with `1/4 ≤ a_i < β_i`, `β_i' < b_i ≤ 4` (any margins, so
the buffers can be as thin as T4 needs): for a canonical strong `Ecan` with `Ecan ≤ C·Dcomp` almost
surely, the bundle follows from its tail `T21R5R3Tail` (T3 + T4) alone. -/
theorem t2att_inputR3A_of_tail_bands (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ} (h65 : 65 / 64 ≤ β₁) (hβ₁ : β₁ < β₁')
    (hβ₁γ : β₁' ≤ γ₁) (hγ : γ₁ < γ₂) (hγβ₂ : γ₂ ≤ β₂) (hβ₂ : β₂ < β₂') (h127 : β₂' ≤ 127 / 64)
    (ha₁ : 1 / 4 ≤ a₁) (ha₁β : a₁ < β₁) (hb₁β : β₁' < b₁) (hb₁ : b₁ ≤ 4)
    (ha₂ : 1 / 4 ≤ a₂) (ha₂β : a₂ < β₂) (hb₂β : β₂' < b₂) (hb₂ : b₂ ≤ 4)
    {κ lam a bexp : ℝ} (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a)
    (htail : T21R5R3Tail p Ecan Dcomp C AH (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
      (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp) :
    T21R5InputR3A p Ecan Dcomp C AH := by
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, t2attBand p.d β₁ β₁', t2attBand p.d β₂ β₂',
    t2attBand p.d a₁ b₁, t2attBand p.d a₂ b₂, κ, lam, a, bexp, by linarith, hβ₁,
    by linarith, hβ₂, by linarith, by linarith, hγ, ?_, ?_, ?_, ?_,
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact ha₁ hb₁, t2att_band_isCompact ha₂ hb₂, ?_, ?_, ?_, ?_, hbexp, hκ, hlam,
    ha, t2att_midMenuInput_band p hcan hE hC hcomp ha₁ ha₁β h65 hβ₁.le (by linarith) hb₁β hb₁,
    t2att_midMenuInput_band p hcan hE hC hcomp ha₂ ha₂β (by linarith) hβ₂.le h127 hb₂β hb₂,
    htail⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x hx; linarith [hx.2]
  · intro x hx; linarith [hx.1]
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **T2 discharges both attachment conjuncts of `T21R5InputR3A`** at its collars `t2attV_i` and
band buffers `t2attU_i` (collar ratios `9/8 < 11/8 < 13/8 < 15/8`, `γ₁ = 23/16`, `γ₂ = 25/16`):
for a canonical strong `Ecan` with `Ecan ≤ C·Dcomp` almost surely, the bundle follows from its tail
`T21R5R3Tail` (T3 + T4) alone (`t2att_inputR3A_of_tail_bands`). -/
theorem t2att_inputR3A_of_tail (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {κ lam a bexp : ℝ} (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a)
    (htail : T21R5R3Tail p Ecan Dcomp C AH (t2attV₁ p.d) (t2attV₂ p.d) (t2attU₁ p.d)
      (t2attU₂ p.d) κ lam a bexp) :
    T21R5InputR3A p Ecan Dcomp C AH :=
  t2att_inputR3A_of_tail_bands p hcan hE hC hcomp (γ₁ := 23 / 16) (γ₂ := 25 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hbexp hκ hlam ha htail

namespace Interfaces

/-- **T2's retyped field** (`T21R5InputFieldR3` with `T21R5InputR3A`): the per-template form of
`Theorem12OpenInputs6`'s field `transferCount`: for every canonical, strong, normalized `Ecan`, strong competitor `Dcomp`,
optimal constant `C` and positive-probability template, there are caps `AH` above any threshold
at which `T21R5InputR3A` holds (it does not involve `κc` or `p_*`). -/
def T21R5InputFieldR3A (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5InputR3A p Ecan Dcomp C AH

/-- **The retyped field as `Theorem12OpenInputs6.transferCount`**: `T21R5InputFieldR3A` gives
`Asm6TransferCountField` (with `pStar := pS₀`), by `t21r5_transferCountDataR3A`. -/
theorem t21r5r3a_asm6TransferCountField (p : Parameters) (h : T21R5InputFieldR3A p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5_transferCountDataR3A p Ecan Dcomp hE hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩


/-- R3A's field asks less than R3's (`t21r5r3a_of_inputR3`). -/
theorem t21r5r3a_inputField_of_R3 (p : Parameters) (h : T21R5InputFieldR3 p) :
    T21R5InputFieldR3A p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t21r5r3a_of_inputR3 hin⟩

/-- **Field 3's transfer count after T2**: for every canonical strong normalized `Ecan`, strong
competitor, optimal constant and positive-probability template, caps `A_H` above any threshold with
constants `κ, lam, a, bexp` at which the **tail** `T21R5R3Tail` holds at T2's collars. This is all
that remains of `T21R5InputFieldR3A` (`t2att_inputFieldR3A_of_tailField`). -/
def T21R5TailFieldT2 (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ ∃ κ lam a bexp : ℝ,
          1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
          T21R5R3Tail p Ecan Dcomp C AH (t2attV₁ p.d) (t2attV₂ p.d) (t2attU₁ p.d)
            (t2attU₂ p.d) κ lam a bexp

/-- **T2 in field form**: the tail field gives `T21R5InputFieldR3A` (both
attachment conjuncts by `t2att_midMenuInput`). -/
theorem t2att_inputFieldR3A_of_tailField (p : Parameters) (h : T21R5TailFieldT2 p) :
    T21R5InputFieldR3A p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, κ, lam, a, bexp, hbexp, hκ, hlam, ha, htail⟩ :=
    h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t2att_inputR3A_of_tail p hCan hE hopt.1 hopt.2.1 hbexp hκ hlam ha htail⟩

/-- **T2 in `Theorem12OpenInputs6`'s form**: the tail field gives
`Asm6TransferCountField p`. -/
theorem t2att_asm6TransferCountField_of_tailField (p : Parameters) (h : T21R5TailFieldT2 p) :
    Asm6TransferCountField p :=
  t21r5r3a_asm6TransferCountField p (t2att_inputFieldR3A_of_tailField p h)

/-- **Field 3's transfer count after T2, at any band collars**: as `T21R5TailFieldT2`, but the
collars `{β_i ≤ ρ ≤ β_i'}`, the buffers `{a_i ≤ ρ ≤ b_i}` and `γ_i` are T3/T4's choice, subject to
the constraints of `t2att_inputR3A_of_tail_bands`. -/
def T21R5TailFieldBands (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧
          ∃ β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam a bexp : ℝ,
          65 / 64 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' ≤ γ₁ ∧ γ₁ < γ₂ ∧ γ₂ ≤ β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 127 / 64 ∧
          1 / 4 ≤ a₁ ∧ a₁ < β₁ ∧ β₁' < b₁ ∧ b₁ ≤ 4 ∧ 1 / 4 ≤ a₂ ∧ a₂ < β₂ ∧ β₂' < b₂ ∧ b₂ ≤ 4 ∧
          1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
          T21R5R3Tail p Ecan Dcomp C AH (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
            (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp

/-- The fixed-collar tail field is an instance of the band one. -/
theorem t2att_tailFieldBands_of_T2 (p : Parameters) (h : T21R5TailFieldT2 p) :
    T21R5TailFieldBands p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, κ, lam, a, bexp, hbexp, hκ, hlam, ha, htail⟩ :=
    h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, 9 / 8, 11 / 8, 13 / 8, 15 / 8, 23 / 16, 25 / 16, 17 / 16, 23 / 16, 25 / 16,
    31 / 16, κ, lam, a, bexp, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hbexp, hκ, hlam, ha, htail⟩

/-- **T2 in field form, any band collars**: the band tail field gives `T21R5InputFieldR3A`. -/
theorem t2att_inputFieldR3A_of_tailFieldBands (p : Parameters) (h : T21R5TailFieldBands p) :
    T21R5InputFieldR3A p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, β₁, β₁', β₂, β₂', γ₁, γ₂, a₁, b₁, a₂, b₂, κ, lam, a, bexp, h65, hβ₁, hβ₁γ,
    hγ, hγβ₂, hβ₂, h127, ha₁, ha₁β, hb₁β, hb₁, ha₂, ha₂β, hb₂β, hb₂, hbexp, hκ, hlam, ha,
    htail⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t2att_inputR3A_of_tail_bands p hCan hE hopt.1 hopt.2.1 h65 hβ₁ hβ₁γ hγ
    hγβ₂ hβ₂ h127 ha₁ ha₁β hb₁β hb₁ ha₂ ha₂β hb₂β hb₂ hbexp hκ hlam ha htail⟩

/-- **T2 in `Theorem12OpenInputs6`'s form, any band collars**. -/
theorem t2att_asm6TransferCountField_of_tailFieldBands (p : Parameters)
    (h : T21R5TailFieldBands p) : Asm6TransferCountField p :=
  t21r5r3a_asm6TransferCountField p (t2att_inputFieldR3A_of_tailFieldBands p h)

/-- IF-15's `I15S21Sublevel` (all `d`) with its last conjunct `S21TransferCountData` replaced by
T21-R5's named hypothesis `T21R5InputR3` (every other conjunct verbatim). -/
def T21R5SublevelR3A (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          T21R5InputR3A p Ecan Dcomp C AH

/-- IF-15's `I15S21SublevelD3` (`d ≤ 3`) with `S21TransferCountData` replaced by `T21R5InputR3A`. -/
def T21R5SublevelR3AD3 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          T21R5InputR3A p Ecan Dcomp C AH

/-- **R5 (T2's retype) in IF-15's exact form (all `d`)**: `T21R5SublevelR3A` gives `I15S21Sublevel`; its last
conjunct `S21TransferCountData` is `t21r5_transferCountDataR3A`, with the canonical density from the
bundle's own SV-21.3 data (`s21_canonicalDensity_actual_annularMetric`). -/
theorem t21r5_sublevelR3A {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ} (hE : Strong p Ecan)
    (hopt : I15OptimalConstant p Ecan Dcomp C) (hsub : S21LocalSublevelInput p Ecan)
    (h : T21R5SublevelR3A p Ecan Dcomp C) : I15S21Sublevel p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric p hE.1.le Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hΛ hdec
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec,
    t21r5_transferCountDataR3A p Ecan Dcomp hE hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- **R5 (T2's retype) in IF-15's exact form (`d ≤ 3`)**: `T21R5SublevelR3AD3` gives `I15S21SublevelD3`. -/
theorem t21r5_sublevelR3AD3 {p : Parameters} (hd3 : p.d ≤ 3) {Ecan Dcomp : Rule p} {C : ℝ}
    (hE : Strong p Ecan) (hopt : I15OptimalConstant p Ecan Dcomp C)
    (hsub : S21LocalSublevelInput p Ecan) (h : T21R5SublevelR3AD3 p Ecan Dcomp C) :
    I15S21SublevelD3 p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric_d3 p hE.1.le hd3 Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hLu hΛ
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ,
    t21r5_transferCountDataR3A p Ecan Dcomp hE hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- IF-15's `I15S21SublevelInputs` with `T21R5SublevelR3A` in place of `I15S21Sublevel`. -/
def T21R5SublevelR3AInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelR3A p Ecan Dcomp C

/-- IF-15's `I15S21SublevelD3Inputs` with `T21R5SublevelR3AD3` in place of `I15S21SublevelD3`. -/
def T21R5SublevelR3AD3Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelR3AD3 p Ecan Dcomp C

theorem t21r5_sublevelR3AInputs {p : Parameters} (h : T21R5SublevelR3AInputs p) :
    I15S21SublevelInputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelR3A hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

theorem t21r5_sublevelR3AD3Inputs {p : Parameters} (hd3 : p.d ≤ 3) (h : T21R5SublevelR3AD3Inputs p) :
    I15S21SublevelD3Inputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelR3AD3 hd3 hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

/-- **Theorem 1.2's field `strongRigidity` with R5 replaced by `T21R5InputR3A`** (all `d`):
`i15_holds_s21_sublevel_xferA` with `I15S21SublevelInputs` from `T21R5SublevelR3AInputs`. -/
theorem t21r5r3a_i15_holds_sublevel_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : T21R5SublevelR3AInputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_xferA p xfer (t21r5_sublevelR3AInputs hin)

/-- The same for `d ≤ 3` (`i15_holds_s21_sublevel_d3_xferA`). -/
theorem t21r5r3a_i15_holds_sublevel_d3_xferA (p : Parameters) (hd3 : p.d ≤ 3)
    (xfer : XferS11InputsA p) (hin : T21R5SublevelR3AD3Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_d3_xferA p hd3 xfer (t21r5_sublevelR3AD3Inputs hd3 hin)


/-- R3A's IF-15 sublevel form asks less than R3's (`t21r5r3a_of_inputR3` on the last conjunct). -/
theorem t21r5r3a_sublevel_of_R3 {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (h : T21R5SublevelR3 p Ecan Dcomp C) : T21R5SublevelR3A p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, hT⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec,
    t21r5r3a_of_inputR3 hT⟩

/-- The same for `d ≤ 3`. -/
theorem t21r5r3a_sublevelD3_of_R3 {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ}
    (h : T21R5SublevelR3D3 p Ecan Dcomp C) : T21R5SublevelR3AD3 p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, hT⟩ := h
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ,
    t21r5r3a_of_inputR3 hT⟩

/-- The field form of `t21r5r3a_of_inputR2`: R2's field gives R3A's. -/
theorem t21r5r3a_inputField_of_R2 (p : Parameters) (h : T21R5InputFieldR2 p) :
    T21R5InputFieldR3A p :=
  t21r5r3a_inputField_of_R3 p (t21r5r3_inputField_of_R2 p h)


end Interfaces


end PositiveQMetric

#print axioms PositiveQMetric.t2att_geoContact_iff
#print axioms PositiveQMetric.t2att_target_iff_geodesicPoints
#print axioms PositiveQMetric.t2att_shell_contraction
#print axioms PositiveQMetric.t2att_nested_span_bound
#print axioms PositiveQMetric.t2att_access
#print axioms PositiveQMetric.t2att_menuInput_mono
#print axioms PositiveQMetric.t2att_menuInput_of_attachR
#print axioms PositiveQMetric.t2att_midMenu_of_target
#print axioms PositiveQMetric.t2att_midMenuInput
#print axioms PositiveQMetric.t2att_midAttachment_of_access
#print axioms PositiveQMetric.t2att_menu_data_of_cappedWitness
#print axioms PositiveQMetric.t2att_visited_event_shell
#print axioms PositiveQMetric.t2att_transfer_fields_shell
#print axioms PositiveQMetric.t21r5_transferCountDataR3A
#print axioms PositiveQMetric.t21r5r3a_of_inputR3
#print axioms PositiveQMetric.t2att_internalEDist_localize
#print axioms PositiveQMetric.t2att_pointAccess_localize
#print axioms PositiveQMetric.t2att_menuInput_localize
#print axioms PositiveQMetric.t2att_band_escape
#print axioms PositiveQMetric.t2att_band_isCompact
#print axioms PositiveQMetric.t2att_midMenuInput_band
#print axioms PositiveQMetric.t2att_inputR3A_of_tail
#print axioms PositiveQMetric.Interfaces.t21r5r3a_asm6TransferCountField
#print axioms PositiveQMetric.Interfaces.t21r5r3a_inputField_of_R3
#print axioms PositiveQMetric.Interfaces.t2att_inputFieldR3A_of_tailField
#print axioms PositiveQMetric.Interfaces.t2att_asm6TransferCountField_of_tailField
#print axioms PositiveQMetric.t21r5r3a_of_inputR2
#print axioms PositiveQMetric.t21r5r3a_not_R3_of_not_R3A
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR3A
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR3AD3
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR3AInputs
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR3AD3Inputs
#print axioms PositiveQMetric.Interfaces.t21r5r3a_i15_holds_sublevel_xferA
#print axioms PositiveQMetric.Interfaces.t21r5r3a_i15_holds_sublevel_d3_xferA
#print axioms PositiveQMetric.Interfaces.t21r5r3a_sublevel_of_R3
#print axioms PositiveQMetric.Interfaces.t21r5r3a_sublevelD3_of_R3
#print axioms PositiveQMetric.Interfaces.t21r5r3a_inputField_of_R2
#print axioms PositiveQMetric.t2att_inputR3A_of_tail_bands
#print axioms PositiveQMetric.Interfaces.t2att_tailFieldBands_of_T2
#print axioms PositiveQMetric.Interfaces.t2att_inputFieldR3A_of_tailFieldBands
#print axioms PositiveQMetric.Interfaces.t2att_asm6TransferCountField_of_tailFieldBands
#print axioms PositiveQMetric.t2att_midContact_length_pos
#print axioms PositiveQMetric.t2att_midContact_of_cappedWitness
#print axioms PositiveQMetric.t2att_menuInput_mono_U
#print axioms PositiveQMetric.t2att_midMenuInput_general
