import PositiveQMetric.S21.T21R5W2Cert
import PositiveQMetric.S21.T21R5R4Meas
import PositiveQMetric.S21.ShellQuantile
import PositiveQMetric.S21.LabelShellClose
import PositiveQMetric.S12.T12LSGeom
import PositiveQMetric.Prelim.E24InternalTransfer
import PositiveQMetric.Prelim.E24LocalVersion
import PositiveQMetric.Prelim.E24CrossingLocality
import PositiveQMetric.S18.T18WL

/-!
# T3d-CertLocal: locality of the label certificate's crossing and thin-shell clauses

T3c's density of certified labels (`t21r5w2g_certDensityB_bundle`, `S21/T21R5W2Cert.lean`) takes
each clause of the certificate as a `T21R5W2LocalClause p 5 W q`: at every grid site the failure
`{g | ¬ W g z j}` is a.e. equal to an event of the field on the wide label domain
`t21r5w2VB 5 z 64^j` modulo constants, with marginal `≤ q`. This file proves it for

* **(a), (a″)** the lower crossing of a closed cubical annulus `[ρa, ρb]·64^j`, `1/2 < ρa < ρb < 5`,
  in the label unit `s21Unit p 64^j z` (clause (a) of `T21R5LabelCert` at `(P.ρ₁', P.ρ₂')`, and
  R5′'s gap-annulus crossing `(ρS, ρX)`, `ρX < 4`, of R7-F3Final's `T21R5LabelCertF`, which has the
  same shape), for the canonical rule (any `PreStrong` rule with a.s. bounded metric balls);
* **(b)** R3c's thin-shell contract `S21BShellContract` on the shells `64^j · Rsh k`,
  `1/2 < Rsh k < 5` (the bundle's `3 < Rsh k < 15/4`), for the canonical rule and **every** strong
  competitor (any two `PreStrong` rules: no bounded balls needed);

and packages them with their marginals (`s21_labelCert_lowerCrossing`,
`t21r5_labelShellProb_uniform_unconditional`) in **`t21r5_labelCert_local_ab`**.

Proof (pattern of `t21r5w2_crossingEventLocalOn`): recentre the field on `∂B(z, 64^j)`; Weyl scaling
for constants turns the label unit into the deterministic `|64^j|^{ξQ}`; `PreStrong.locality` on the
open domain gives equal internal metrics for two fields with equal recentred restrictions; the
deterministic facts below show each clause depends only on those internal metrics;
`e24_localVersion_of_fiber` gives the version measurable for the field on the domain. Null
measurability: (a) Borel through compact boundary pairs (A.4's miss sets), (b) universally
measurable (`T21R5R4Meas.um_contractC`, Lemma A.8).

Deterministic facts:
* `lcl_isCurve_of_sameInternal`, `lcl_len_eq_of_sameInternal`: a finite-length curve of `A` in `V`
  is a curve of `A'` with the same length when `A`, `A'` have the same internal metric on `V`
  (continuity of the length function, `t12ls_curveLength_small`);
* `lcl_internalSetDist_eq_of_sameInternal`; `lcl_shellExcess_le_of` (comparison of excesses);
  `lcl_shellContract_scale_iff` (the contract is invariant under a common scaling of `D`, `E` and the
  unit); `lcl_shellContract_iff_of_sameInternal`;
* `lcl_cut_times`, `lcl_crossing_of_internal`, `lcl_crossing_iff_internal`,
  `lcl_crossing_iff_boundary`: for a length metric with continuous identity map, the hole-to-outside
  crossing of a closed annulus equals its boundary-to-boundary crossing, globally or internally in any
  set containing the annulus.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric
open HigherDimLQGMetric.DGZ (linfDist)

attribute [local instance] epigraphBorel

/-! ### 1. Curves, lengths and internal set distances of metrics with equal internal metrics -/

section Transfer

variable {α : Type*}

/-- **A finite-length curve in `V` transfers** between two metrics with the same internal metric on
`V`: `A'(P s, P t) ≤ len_A(P|[s,t])`, which is small for `|s − t|` small. -/
theorem lcl_isCurve_of_sameInternal {A A' : ExtMetric α} {V : Set α}
    (h : E24SameInternal A A' V) {P : ℝ → α} {a b : ℝ} (hP : A.IsCurve P a b)
    (hfin : A.len P a b < ⊤) (hV : MapsTo P (Icc a b) V) : A'.IsCurve P a b := by
  refine ⟨hP.1, ?_⟩
  rw [EMetric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  have hfin' : curveLength (A.pt ∘ P) a b ≠ ⊤ := hfin.ne
  obtain ⟨δ, hδ, hδL⟩ := T12LS.t12ls_curveLength_small hP.2 hfin' hr
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun s hs hst => ?_⟩
  have hd : |s - t| < δ := by
    rw [edist_dist, Real.dist_eq] at hst
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 hst
  rw [abs_lt] at hd
  change A' (P s, P t) < ε
  rcases le_total s t with hle | hle
  · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have h1 := e24_dist_le_curveLength h hle (hP.2.mono hsub) (hV.mono_left hsub)
    have h2 := hδL s hs t ht hle (by linarith)
    exact h1.trans_lt (h2.trans hr2)
  · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    have h1 := e24_dist_le_curveLength h hle (hP.2.mono hsub) (hV.mono_left hsub)
    have h2 := hδL t ht s hs hle (by linarith)
    rw [A'.comm]
    exact h1.trans_lt (h2.trans hr2)

/-- The transferred curve has the same length. -/
theorem lcl_len_eq_of_sameInternal {A A' : ExtMetric α} {V : Set α}
    (h : E24SameInternal A A' V) {P : ℝ → α} {a b : ℝ} (hP : A.IsCurve P a b)
    (hfin : A.len P a b < ⊤) (hV : MapsTo P (Icc a b) V) : A'.len P a b = A.len P a b :=
  e24_curveLength_eq h hP.2 (lcl_isCurve_of_sameInternal h hP hfin hV).2 hV

/-- Internal set distances in any `U ⊆ V` agree. -/
theorem lcl_internalSetDist_eq_of_sameInternal {A A' : ExtMetric α} {V U : Set α} (hUV : U ⊆ V)
    (h : E24SameInternal A A' V) (K₁ K₂ : Set U) :
    A'.internalSetDist U K₁ K₂ = A.internalSetDist U K₁ K₂ := by
  unfold ExtMetric.internalSetDist ExtMetric.internal
  refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => ?_
  exact e24_internal_eq_of_sameInternal hUV h x.1 y.1

/-- Internal set distances scale. -/
theorem lcl_internalSetDist_scale (E : ExtMetric α) {l : ℝ} (hl : 0 < l) (U : Set α)
    (K₁ K₂ : Set U) :
    (E.scale l hl).internalSetDist U K₁ K₂ = ENNReal.ofReal l * E.internalSetDist U K₁ K₂ := by
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  unfold ExtMetric.internalSetDist
  simp only [ExtMetric.internal_scale, ENNReal.mul_iInf_of_ne hl0 ENNReal.ofReal_ne_top]

end Transfer

/-! ### 2. The shell excess: comparison, scaling, locality -/

section Shell

variable {d : ℕ}

/-- **Comparison of shell excesses**: if every pair of finite-length crossing arms of `D₁` is a pair
of finite-length crossing arms of `D₂` with a term at least as large, the excess of `(D₁, E₁, s₁)` is
at most that of `(D₂, E₂, s₂)`. -/
theorem lcl_shellExcess_le_of {D₁ E₁ D₂ E₂ : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ}
    {ε s₁ s₂ : ℝ} {k : ℕ}
    (h : ∀ (Am : ℝ → Space d) (am bm : ℝ) (Ap : ℝ → Space d) (ap bp : ℝ),
      S19.b2ShellArm z R k Am am bm → D₁.IsCurve Am am bm → D₁.len Am am bm < ⊤ →
      S19.b2ShellArm z R k Ap ap bp → D₁.IsCurve Ap ap bp → D₁.len Ap ap bp < ⊤ →
      D₂.IsCurve Am am bm ∧ D₂.len Am am bm < ⊤ ∧ D₂.IsCurve Ap ap bp ∧ D₂.len Ap ap bp < ⊤ ∧
      (E₁.internalSetDist (S19.b2Shell z R k) (Subtype.val ⁻¹' (Am '' Icc am bm))
          (Subtype.val ⁻¹' (Ap '' Icc ap bp)) -
        ENNReal.ofReal ε * (D₁.len Am am bm + D₁.len Ap ap bp)) / ENNReal.ofReal s₁ ≤
      (E₂.internalSetDist (S19.b2Shell z R k) (Subtype.val ⁻¹' (Am '' Icc am bm))
          (Subtype.val ⁻¹' (Ap '' Icc ap bp)) -
        ENNReal.ofReal ε * (D₂.len Am am bm + D₂.len Ap ap bp)) / ENNReal.ofReal s₂) :
    s21BShellExcess D₁ E₁ z R ε s₁ k ≤ s21BShellExcess D₂ E₂ z R ε s₂ k := by
  conv_lhs => unfold s21BShellExcess
  refine iSup_le fun Am => iSup_le fun am => iSup_le fun bm => iSup_le fun hAm =>
    iSup_le fun hDm => iSup_le fun hlm => iSup_le fun Ap => iSup_le fun ap => iSup_le fun bp =>
    iSup_le fun hAp => iSup_le fun hDp => iSup_le fun hlp => ?_
  obtain ⟨hDm', hlm', hDp', hlp', hle⟩ := h Am am bm Ap ap bp hAm hDm hlm hAp hDp hlp
  refine hle.trans ?_
  unfold s21BShellExcess
  exact le_iSup_of_le Am <| le_iSup_of_le am <| le_iSup_of_le bm <| le_iSup_of_le hAm <|
    le_iSup_of_le hDm' <| le_iSup_of_le hlm' <| le_iSup_of_le Ap <| le_iSup_of_le ap <|
    le_iSup_of_le bp <| le_iSup_of_le hAp <| le_iSup_of_le hDp' <| le_iSup_of_le hlp' le_rfl

/-- The contract is antitone in the excesses. -/
theorem lcl_shellContract_of_excess_le {D₁ E₁ D₂ E₂ : ExtMetric (Space d)} {z : Space d}
    {R : ℕ → ℝ} {ε s₁ s₂ qR Hr : ℝ}
    (hle : ∀ k, s21BShellExcess D₁ E₁ z R ε s₁ k ≤ s21BShellExcess D₂ E₂ z R ε s₂ k)
    (h : S21BShellContract D₂ E₂ z R ε s₂ qR Hr) : S21BShellContract D₁ E₁ z R ε s₁ qR Hr :=
  (ENNReal.tsum_le_tsum fun k => by gcongr; exact hle k).trans h

/-- The excess term under a common scaling. -/
theorem lcl_term_scale {l : ℝ} (hl : 0 < l) (I L₁ L₂ : ℝ≥0∞) (ε s : ℝ) :
    (ENNReal.ofReal l * I - ENNReal.ofReal ε * (ENNReal.ofReal l * L₁ + ENNReal.ofReal l * L₂)) /
        ENNReal.ofReal (l * s) = (I - ENNReal.ofReal ε * (L₁ + L₂)) / ENNReal.ofReal s := by
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have hlt : ENNReal.ofReal l ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [show ENNReal.ofReal ε * (ENNReal.ofReal l * L₁ + ENNReal.ofReal l * L₂) =
      ENNReal.ofReal l * (ENNReal.ofReal ε * (L₁ + L₂)) by ring,
    ← ENNReal.mul_sub (fun _ _ => hlt), ENNReal.ofReal_mul hl.le,
    ENNReal.mul_div_mul_left _ _ hl0 hlt]

/-- **The shell excess is invariant under a common scaling** of `D`, `E` and the unit. -/
theorem lcl_shellExcess_scale (D E : ExtMetric (Space d)) {l : ℝ} (hl : 0 < l) (z : Space d)
    (R : ℕ → ℝ) (ε s : ℝ) (k : ℕ) :
    s21BShellExcess (D.scale l hl) (E.scale l hl) z R ε (l * s) k =
      s21BShellExcess D E z R ε s k := by
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have hcurve : ∀ (P : ℝ → Space d) (a b : ℝ), (D.scale l hl).IsCurve P a b ↔ D.IsCurve P a b :=
    fun P a b => and_congr_right fun _ => D.continuousOn_scale_iff l hl P _
  have hfin : ∀ (P : ℝ → Space d) (a b : ℝ), (D.scale l hl).len P a b < ⊤ ↔ D.len P a b < ⊤ := by
    intro P a b
    rw [D.len_scale l hl, ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨-, h⟩ | h | h)
      · exact h
      · exact absurd h hl0
      · rw [h]; exact ENNReal.zero_lt_top
    · intro h; exact Or.inl ⟨ENNReal.ofReal_lt_top, h⟩
  apply le_antisymm
  · refine lcl_shellExcess_le_of fun Am am bm Ap ap bp _ hDm hlm _ hDp hlp => ?_
    refine ⟨(hcurve _ _ _).1 hDm, (hfin _ _ _).1 hlm, (hcurve _ _ _).1 hDp, (hfin _ _ _).1 hlp,
      le_of_eq ?_⟩
    rw [lcl_internalSetDist_scale, D.len_scale l hl, D.len_scale l hl, lcl_term_scale hl]
  · refine lcl_shellExcess_le_of fun Am am bm Ap ap bp _ hDm hlm _ hDp hlp => ?_
    refine ⟨(hcurve _ _ _).2 hDm, (hfin _ _ _).2 hlm, (hcurve _ _ _).2 hDp, (hfin _ _ _).2 hlp,
      le_of_eq ?_⟩
    rw [lcl_internalSetDist_scale, D.len_scale l hl, D.len_scale l hl, lcl_term_scale hl]

/-- **The shell contract is invariant under a common scaling** of `D`, `E` and the unit. -/
theorem lcl_shellContract_scale_iff (D E : ExtMetric (Space d)) {l : ℝ} (hl : 0 < l)
    (z : Space d) (R : ℕ → ℝ) (ε s qR Hr : ℝ) :
    S21BShellContract (D.scale l hl) (E.scale l hl) z R ε (l * s) qR Hr ↔
      S21BShellContract D E z R ε s qR Hr := by
  unfold S21BShellContract
  simp only [lcl_shellExcess_scale]

/-- One direction of the locality of the excess: the closed shell lies in `V`, on which both pairs
have the same internal metrics. -/
theorem lcl_shellExcess_le_of_sameInternal {D₁ E₁ D₂ E₂ : ExtMetric (Space d)} {V : Set (Space d)}
    (hD : E24SameInternal D₁ D₂ V) (hE : E24SameInternal E₁ E₂ V) {z : Space d} {R : ℕ → ℝ}
    {k : ℕ} (hshell : ∀ x, R k ≤ linfDist z x → linfDist z x ≤ R (k + 1) → x ∈ V) (ε s : ℝ) :
    s21BShellExcess D₁ E₁ z R ε s k ≤ s21BShellExcess D₂ E₂ z R ε s k := by
  have hUV : S19.b2Shell z R k ⊆ V := fun x hx => hshell x hx.1.le hx.2.le
  refine lcl_shellExcess_le_of fun Am am bm Ap ap bp hAm hDm hlm hAp hDp hlp => ?_
  have hVm : MapsTo Am (Icc am bm) V := fun t ht => hshell _ (hAm.2.2.1 t ht).1 (hAm.2.2.1 t ht).2
  have hVp : MapsTo Ap (Icc ap bp) V := fun t ht => hshell _ (hAp.2.2.1 t ht).1 (hAp.2.2.1 t ht).2
  have em := lcl_len_eq_of_sameInternal hD hDm hlm hVm
  have ep := lcl_len_eq_of_sameInternal hD hDp hlp hVp
  refine ⟨lcl_isCurve_of_sameInternal hD hDm hlm hVm, em ▸ hlm,
    lcl_isCurve_of_sameInternal hD hDp hlp hVp, ep ▸ hlp, le_of_eq ?_⟩
  rw [em, ep, lcl_internalSetDist_eq_of_sameInternal hUV hE]

/-- **Locality of the shell contract**: it depends on `D`, `E` only through their internal metrics
on a set containing every closed shell. -/
theorem lcl_shellContract_iff_of_sameInternal {D₁ E₁ D₂ E₂ : ExtMetric (Space d)}
    {V : Set (Space d)} (hD : E24SameInternal D₁ D₂ V) (hE : E24SameInternal E₁ E₂ V)
    {z : Space d} {R : ℕ → ℝ}
    (hshell : ∀ k x, R k ≤ linfDist z x → linfDist z x ≤ R (k + 1) → x ∈ V) (ε s qR Hr : ℝ) :
    S21BShellContract D₁ E₁ z R ε s qR Hr ↔ S21BShellContract D₂ E₂ z R ε s qR Hr :=
  ⟨lcl_shellContract_of_excess_le fun k =>
      lcl_shellExcess_le_of_sameInternal hD.symm hE.symm (hshell k) ε s,
    lcl_shellContract_of_excess_le fun k =>
      lcl_shellExcess_le_of_sameInternal hD hE (hshell k) ε s⟩

end Shell

/-! ### 3. The lower crossing of a closed annulus: hole-to-outside = boundary-to-boundary -/

section Crossing

variable {d : ℕ}

/-- Cutting a continuous real function between its first visit of the level `r₂` and the last
earlier visit of the level `r₁` (`f 0 ≤ r₁ < r₂ ≤ f 1`; general form of `e24_cut_times`). -/
theorem lcl_cut_times {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (h0 : f 0 ≤ r₁) (h1 : r₂ ≤ f 1) :
    ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ 1 ∧ f τ₁ = r₁ ∧ f τ₂ = r₂ ∧
      ∀ τ ∈ Icc τ₁ τ₂, r₁ ≤ f τ ∧ f τ ≤ r₂ := by
  set S₂ := {τ ∈ Icc (0 : ℝ) 1 | r₂ ≤ f τ} with hS₂
  have hS₂c : IsClosed S₂ := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS₂ne : S₂.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hS₂bdd : BddBelow S₂ := ⟨0, fun τ hτ => hτ.1.1⟩
  set τ₂ := sInf S₂ with hτ₂
  have hτ₂mem : τ₂ ∈ S₂ := hS₂c.csInf_mem hS₂ne hS₂bdd
  have hτ₂lt : ∀ τ ∈ Icc (0 : ℝ) 1, τ < τ₂ → f τ < r₂ := by
    intro τ hτ hlt
    by_contra hge
    exact not_le.2 hlt (csInf_le hS₂bdd ⟨hτ, not_lt.1 hge⟩)
  have hτ₂pos : 0 < τ₂ := by
    rcases (hτ₂mem.1.1).lt_or_eq with h | h
    · exact h
    · have := hτ₂mem.2; rw [← h] at this; linarith
  have hfτ₂ : f τ₂ = r₂ := by
    refine le_antisymm ?_ hτ₂mem.2
    have hcl : IsClosed {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ r₂} :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 τ₂ ⊆ {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ r₂} := fun τ hτ =>
      ⟨⟨hτ.1, hτ.2.le.trans hτ₂mem.1.2⟩, (hτ₂lt τ ⟨hτ.1, hτ.2.le.trans hτ₂mem.1.2⟩ hτ.2).le⟩
    have hmem : τ₂ ∈ closure (Ico 0 τ₂) := by
      rw [closure_Ico hτ₂pos.ne]; exact ⟨hτ₂pos.le, le_rfl⟩
    exact (hcl.closure_subset_iff.2 hsub hmem).2
  set S₁ := {τ ∈ Icc (0 : ℝ) τ₂ | f τ ≤ r₁} with hS₁
  have hS₁c : IsClosed S₁ :=
    (hf.mono (Icc_subset_Icc le_rfl hτ₂mem.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hS₁ne : S₁.Nonempty := ⟨0, ⟨le_rfl, hτ₂pos.le⟩, h0⟩
  have hS₁bdd : BddAbove S₁ := ⟨τ₂, fun τ hτ => hτ.1.2⟩
  set τ₁ := sSup S₁ with hτ₁
  have hτ₁mem : τ₁ ∈ S₁ := hS₁c.csSup_mem hS₁ne hS₁bdd
  have hτ₁gt : ∀ τ ∈ Icc (0 : ℝ) τ₂, τ₁ < τ → r₁ < f τ := by
    intro τ hτ hlt
    by_contra hle
    exact not_le.2 hlt (le_csSup hS₁bdd ⟨hτ, not_lt.1 hle⟩)
  have hτ₁lt : τ₁ < τ₂ := by
    rcases (hτ₁mem.1.2).lt_or_eq with h | h
    · exact h
    · have := hτ₁mem.2; rw [h, hfτ₂] at this; linarith
  have hfτ₁ : f τ₁ = r₁ := by
    refine le_antisymm hτ₁mem.2 ?_
    have hcl : IsClosed {τ ∈ Icc (0 : ℝ) 1 | r₁ ≤ f τ} :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ioc τ₁ τ₂ ⊆ {τ ∈ Icc (0 : ℝ) 1 | r₁ ≤ f τ} := fun τ hτ =>
      ⟨⟨hτ₁mem.1.1.trans hτ.1.le, hτ.2.trans hτ₂mem.1.2⟩,
        (hτ₁gt τ ⟨hτ₁mem.1.1.trans hτ.1.le, hτ.2⟩ hτ.1).le⟩
    have hmem : τ₁ ∈ closure (Ioc τ₁ τ₂) := by
      rw [closure_Ioc hτ₁lt.ne]; exact ⟨le_rfl, hτ₁lt.le⟩
    exact (hcl.closure_subset_iff.2 hsub hmem).2
  refine ⟨τ₁, τ₂, hτ₁mem.1.1, hτ₁lt.le, hτ₂mem.1.2, hfτ₁, hfτ₂, fun τ hτ => ⟨?_, ?_⟩⟩
  · rcases hτ.1.lt_or_eq with h | h
    · exact (hτ₁gt τ ⟨hτ₁mem.1.1.trans hτ.1, hτ.2⟩ h).le
    · rw [← h, hfτ₁]
  · rcases hτ.2.lt_or_eq with h | h
    · exact (hτ₂lt τ ⟨hτ₁mem.1.1.trans hτ.1, h.le.trans hτ₂mem.1.2⟩ h).le
    · rw [h, hfτ₂]

/-- **The hole-to-outside crossing of a closed annulus from its boundary-to-boundary internal
crossing** in any set `V` containing the closed annulus (length metric, Euclidean-continuous
identity map): a short global path is cut between its first visit of the outer boundary and the last
earlier visit of the inner boundary; the piece stays in the closed annulus. -/
theorem lcl_crossing_of_internal (A : ExtMetric (Space d)) (hL : A.IsLength)
    (hval : Continuous A.val) (z : Space d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) {V : Set (Space d)}
    (hV : ∀ x, r₁ ≤ cubicalRadius (x - z) → cubicalRadius (x - z) ≤ r₂ → x ∈ V) (t : ℝ≥0∞)
    (h : ∀ x y : Space d, cubicalRadius (x - z) = r₁ → cubicalRadius (y - z) = r₂ →
      t ≤ internalEDist (A.pt '' V) (A.pt x) (A.pt y)) :
    ∀ x y : Space d, cubicalRadius (x - z) ≤ r₁ → r₂ ≤ cubicalRadius (y - z) → t ≤ A (x, y) := by
  intro x y hx hy
  by_contra hlt
  rw [not_le] at hlt
  have hlen : internalEDist univ (A.pt x) (A.pt y) < t := by
    rw [hL x y]; exact hlt
  obtain ⟨γγ, hγ⟩ := iInf_lt_iff.1 hlen
  set γ := γγ.1
  let F : ℝ → A.Space := γ.extend
  have hFc : Continuous F := γ.continuous_extend
  let f : ℝ → ℝ := fun τ => cubicalRadius (A.val (F τ) - z)
  have hfc : Continuous f :=
    Interfaces.i11_cubicalRadius_continuous.comp ((hval.comp hFc).sub continuous_const)
  have hf0 : f 0 ≤ r₁ := by
    simp only [f, F, Path.extend_zero]; exact hx
  have hf1 : r₂ ≤ f 1 := by
    simp only [f, F, Path.extend_one]; exact hy
  obtain ⟨τ₁, τ₂, h0τ₁, h12, hτ₂1, hfτ₁, hfτ₂, hshell⟩ :=
    lcl_cut_times hfc.continuousOn hr hf0 hf1
  have hmaps : MapsTo F (Icc τ₁ τ₂) (A.pt '' V) := fun τ hτ =>
    ⟨A.val (F τ), hV _ (hshell τ hτ).1 (hshell τ hτ).2, rfl⟩
  have hle := internalEDist_le_curveLength h12 hFc.continuousOn hmaps
  have hmono : curveLength F τ₁ τ₂ ≤ curveLength F 0 1 := curveLength_mono F h0τ₁ hτ₂1
  have hkey := h (A.val (F τ₁)) (A.val (F τ₂)) hfτ₁ hfτ₂
  have : t ≤ pathLength γ := hkey.trans (hle.trans hmono)
  exact absurd hγ (not_lt.2 this)

/-- **The crossing is an internal crossing**: hole-to-outside global bound iff boundary-to-boundary
internal bound in any `V` containing the closed annulus. -/
theorem lcl_crossing_iff_internal (A : ExtMetric (Space d)) (hL : A.IsLength)
    (hval : Continuous A.val) (z : Space d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) {V : Set (Space d)}
    (hV : ∀ x, r₁ ≤ cubicalRadius (x - z) → cubicalRadius (x - z) ≤ r₂ → x ∈ V) (t : ℝ≥0∞) :
    (∀ x y : Space d, cubicalRadius (x - z) ≤ r₁ → r₂ ≤ cubicalRadius (y - z) → t ≤ A (x, y)) ↔
      ∀ x y : Space d, cubicalRadius (x - z) = r₁ → cubicalRadius (y - z) = r₂ →
        t ≤ internalEDist (A.pt '' V) (A.pt x) (A.pt y) :=
  ⟨fun h x y hx hy => (h x y hx.le hy.ge).trans
      (edist_le_internalEDist (A.pt '' V) (A.pt x) (A.pt y)),
    lcl_crossing_of_internal A hL hval z hr hV t⟩

/-- **The crossing is a boundary crossing** (global distances between the two boundary spheres). -/
theorem lcl_crossing_iff_boundary (A : ExtMetric (Space d)) (hL : A.IsLength)
    (hval : Continuous A.val) (z : Space d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) (t : ℝ≥0∞) :
    (∀ x y : Space d, cubicalRadius (x - z) ≤ r₁ → r₂ ≤ cubicalRadius (y - z) → t ≤ A (x, y)) ↔
      ∀ x y : Space d, cubicalRadius (x - z) = r₁ → cubicalRadius (y - z) = r₂ → t ≤ A (x, y) := by
  refine ⟨fun h x y hx hy => h x y hx.le hy.ge, fun h =>
    lcl_crossing_of_internal A hL hval z hr (V := univ) (fun _ _ _ => mem_univ _) t ?_⟩
  intro x y hx hy
  have hi : A.pt '' univ = univ := by
    ext w; exact ⟨fun _ => mem_univ w, fun _ => ⟨A.val w, mem_univ _, rfl⟩⟩
  rw [hi, hL x y]
  exact h x y hx hy

/-- The boundary pairs of a cubical annulus form a compact set. -/
theorem lcl_isCompact_bdryPairs (z : Space d) (r₁ r₂ : ℝ) :
    IsCompact {k : Space d × Space d |
      cubicalRadius (k.1 - z) = r₁ ∧ cubicalRadius (k.2 - z) = r₂} := by
  have hc : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hcl : IsClosed {k : Space d × Space d |
      cubicalRadius (k.1 - z) = r₁ ∧ cubicalRadius (k.2 - z) = r₂} :=
    (isClosed_eq (hc.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hc.comp continuous_snd) continuous_const)
  refine ((isCompact_closedBall z (Real.sqrt d * |r₁|)).prod
    (isCompact_closedBall z (Real.sqrt d * |r₂|))).of_isClosed_subset hcl ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left (by rw [hx]; exact le_abs_self _) hs)
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left (by rw [hy]; exact le_abs_self _) hs)

end Crossing

/-! ### 4. The random part: locality on any open set containing the clause's annuli -/

/-- The label unit is a Borel function of the field. -/
theorem lcl_measurable_s21Unit (p : Parameters) (R : ℝ) (z : Space p.d) :
    Measurable (fun h : Distribution p.d => s21Unit p R z h) :=
  measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left R z)))

/-- **The boundary-crossing failure in the label unit is a Borel set of fields** (A.4's miss sets
on the compact set of boundary pairs). -/
theorem lcl_bdryCrossing_measurable (p : Parameters) {A : Rule p} (hB : BorelRule A) (aG : ℝ)
    (z : Space p.d) (R r₁ r₂ : ℝ) :
    MeasurableSet {g : Distribution p.d | ¬ ∀ x y : Space p.d, cubicalRadius (x - z) = r₁ →
      cubicalRadius (y - z) = r₂ → ENNReal.ofReal (aG * s21Unit p R z g) ≤ (A g).toExtMetric (x, y)} := by
  set T := {k : Space p.d × Space p.d |
    cubicalRadius (k.1 - z) = r₁ ∧ cubicalRadius (k.2 - z) = r₂} with hT
  have hTc : IsCompact T := lcl_isCompact_bdryPairs z r₁ r₂
  have hs := lcl_measurable_s21Unit p R z
  have heq : {g : Distribution p.d | ¬ ∀ x y : Space p.d, cubicalRadius (x - z) = r₁ →
      cubicalRadius (y - z) = r₂ → ENNReal.ofReal (aG * s21Unit p R z g) ≤ (A g).toExtMetric (x, y)} =
      ⋃ q : ℚ, ((fun h => epi (A h)) ⁻¹' (Appendix.EpigraphFun.miss T (ENNReal.ofReal q))ᶜ) ∩
        {h | ENNReal.ofReal q < ENNReal.ofReal (aG * s21Unit p R z h)} := by
    ext h
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_compl_iff,
      Appendix.EpigraphFun.miss, not_forall, not_le, not_lt]
    constructor
    · rintro ⟨x, y, hx, hy, hlt⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      exact ⟨q, ⟨(x, y), ⟨hx, hy⟩, hq1.le⟩, hq2⟩
    · rintro ⟨q, ⟨k, ⟨hk1, hk2⟩, hkq⟩, hq⟩
      exact ⟨k.1, k.2, hk1, hk2, lt_of_le_of_lt hkq hq⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  exact (hB (Appendix.EpigraphFun.isOpen_miss hTc _).measurableSet).compl.inter
    (measurableSet_lt measurable_const (ENNReal.measurable_ofReal.comp (measurable_const.mul hs)))

/-- Weyl scaling for constants, almost surely for all constants at once. -/
theorem lcl_ae_scale (p : Parameters) {A : Rule p} (hApre : PreStrong p A) :
    ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
  have hid := (i11_isNormalizedLGF_id p).1
  filter_upwards [hApre.weyl (i11Law p) id hid.isLGFPlusCont,
    hApre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
  exact s18b2_addConst_eq_scale (fun g => (A g).toExtMetric) h (fun f x y => hW f x y) hL κ

/-- The label unit after recentring: `e^{-ξ h_R(z)} s_R(z) = |R|^{ξQ}`. -/
theorem lcl_unit_recentre (p : Parameters) (R : ℝ) (z : Space p.d) (h : Distribution p.d) :
    Real.exp (p.ξ.1 * -HigherDimLQGMetric.sphereAvg h R z) * s21Unit p R z h =
      |R| ^ (p.ξ.1 * Q p) := by
  unfold s21Unit
  rw [mul_left_comm, ← Real.exp_add,
    show p.ξ.1 * -HigherDimLQGMetric.sphereAvg h R z + p.ξ.1 * HigherDimLQGMetric.sphereAvg h R z = 0
      by ring, Real.exp_zero, mul_one]

/-- **Locality of the lower crossing of a closed annulus `[ρa R, ρb R]` in the label unit**, on any
open `J` containing the closed annulus and the unit sphere `∂B(z, R)`, for a `PreStrong` rule with
a.s. bounded metric balls (the canonical rule). -/
theorem lcl_crossClause_localOn (p : Parameters) {A : Rule p} (hApre : PreStrong p A)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (A h).toExtMetric) (aG ρa ρb : ℝ)
    (hab : ρa < ρb) (z : Space p.d) {R : ℝ} (hR : 0 < R)
    (J : TopologicalSpace.Opens (Space p.d)) (hS : Metric.sphere z R ⊆ (J : Set (Space p.d)))
    (hM : ∀ x, ρa * R ≤ cubicalRadius (x - z) → cubicalRadius (x - z) ≤ ρb * R →
      x ∈ (J : Set (Space p.d))) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      {g | ¬ ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρa * R → ρb * R ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (aG * s21Unit p R z g) ≤ (A g).toExtMetric (x, y)} =ᵐ[i11Law p] F := by
  have hr : ρa * R < ρb * R := mul_lt_mul_of_pos_right hab hR
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    HigherDimLQGMetric.addConst ω (-HigherDimLQGMetric.sphereAvg ω R z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : HigherDimLQGMetric.IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R z).neg
  obtain ⟨FA, -, hFA⟩ := hApre.locality (i11Law p) gf hgf.isLGFPlusCont J
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (A (gf h)) J q.1 q.2 = FA (HigherDimLQGMetric.restrictTo J (gf h)) q) ∧
    (A (gf h)).toExtMetric.IsLength ∧ MetricBallsBoundedInput (A h).toExtMetric
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [lcl_ae_scale p hApre, hFA, hApre.length (i11Law p) gf hgf.isLGFPlusCont,
      hballs] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hval : ∀ h, Good h → Continuous (A (gf h)).toExtMetric.val := by
    intro h hg
    have hc : Continuous (A h).toExtMetric.val := t18wl_continuous_val_of_mbb (A h) hg.2.2.2
    have e := hg.1 (-HigherDimLQGMetric.sphereAvg h R z)
    change Continuous (A (HigherDimLQGMetric.addConst h
      (-HigherDimLQGMetric.sphereAvg h R z))).toExtMetric.val
    rw [e]
    exact t18wl_continuous_val_scale hc _ _
  set c : ℝ := aG * |R| ^ (p.ξ.1 * Q p) with hc
  -- Weyl scaling turns the label unit into the deterministic `|R|^{ξQ}`
  have hunit : ∀ h, Good h → ∀ x y : Space p.d,
      (ENNReal.ofReal (aG * s21Unit p R z h) ≤ (A h).toExtMetric (x, y) ↔
        ENNReal.ofReal c ≤ (A (gf h)).toExtMetric (x, y)) := by
    intro h hg x y
    set κ := HigherDimLQGMetric.sphereAvg h R z with hκ
    set l := Real.exp (p.ξ.1 * κ) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hl' : Real.exp (p.ξ.1 * -κ) = l⁻¹ := by rw [hl, ← Real.exp_neg]; ring_nf
    have hAh : (A h).toExtMetric (x, y) = ENNReal.ofReal l * (A (gf h)).toExtMetric (x, y) := by
      have e := congrArg (fun e : ExtMetric (Space p.d) => e (x, y)) (hg.1 (-κ))
      simp only [ExtMetric.scale_apply] at e
      change (A (gf h)).toExtMetric (x, y) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * -κ)) * (A h).toExtMetric (x, y) at e
      rw [e, hl', ← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne',
        ENNReal.ofReal_one, one_mul]
    have hs : aG * s21Unit p R z h = l * c := by
      simp only [s21Unit, hc, hl, hκ]; ring
    have hl0' : ENNReal.ofReal l ≠ 0 := by simpa using hl0
    rw [hAh, hs, ENNReal.ofReal_mul hl0.le]
    exact ENNReal.mul_le_mul_iff_right hl0' ENNReal.ofReal_ne_top
  set Ev := {g : Distribution p.d | ¬ ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρa * R →
    ρb * R ≤ cubicalRadius (y - z) → ENNReal.ofReal (aG * s21Unit p R z g) ≤
      (A g).toExtMetric (x, y)} with hEv
  have hfull : ∀ h, Good h → (h ∈ Ev ↔ ¬ ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρa * R →
      ρb * R ≤ cubicalRadius (y - z) → ENNReal.ofReal c ≤ (A (gf h)).toExtMetric (x, y)) :=
    fun h hg => not_congr (forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      imp_congr_right fun _ => hunit h hg x y)
  -- null-measurability through the Borel boundary event
  have hmeas : NullMeasurableSet Ev (i11Law p) := by
    refine (lcl_bdryCrossing_measurable p hApre.borel aG z R (ρa * R) (ρb * R)).nullMeasurableSet.congr ?_
    filter_upwards [hGood] with h hg
    refine propext ?_
    rw [hfull h hg, lcl_crossing_iff_boundary _ hg.2.2.1 (hval h hg) z hr]
    exact not_congr (forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      imp_congr_right fun _ => hunit h hg x y)
  refine e24_localVersion_of_fiber p (V := J) le_rfl z hR hS Ev hmeas Good hGood ?_
  intro h h' hg hg' hrec
  rw [hfull h hg, hfull h' hg']
  apply not_congr
  rw [lcl_crossing_iff_internal _ hg.2.2.1 (hval h hg) z hr hM,
    lcl_crossing_iff_internal _ hg'.2.2.1 (hval h' hg') z hr hM]
  have hrec' : HigherDimLQGMetric.restrictTo J (gf h) = HigherDimLQGMetric.restrictTo J (gf h') :=
    hrec
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun hx =>
    imp_congr_right fun hy => ?_
  have hxJ : x ∈ (J : Set (Space p.d)) := hM x (by rw [hx]) (by rw [hx]; exact hr.le)
  have hyJ : y ∈ (J : Set (Space p.d)) := hM y (by rw [hy]; exact hr.le) (by rw [hy])
  have e1 := hg.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  have e2 := hg'.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  rw [hrec'] at e1
  have : internal (A (gf h)) J x y = internal (A (gf h')) J x y := e1.trans e2.symm
  change ENNReal.ofReal c ≤ internal (A (gf h)) J x y ↔ ENNReal.ofReal c ≤ internal (A (gf h')) J x y
  rw [this]

/-- **Locality of the thin-shell contract** (R3c's `S21BShellContract`, shells `R · Rs k` about `z`,
label unit `s21Unit p R z`) on any open `J` containing every closed shell and the unit sphere
`∂B(z, R)`, for any two `PreStrong` rules (the canonical rule and every competitor). -/
theorem lcl_shellClause_localOn (p : Parameters) {Ecan Dcomp : Rule p} (hEpre : PreStrong p Ecan)
    (hDpre : PreStrong p Dcomp) (z : Space p.d) {R : ℝ} (hR : 0 < R)
    (J : TopologicalSpace.Opens (Space p.d)) (hS : Metric.sphere z R ⊆ (J : Set (Space p.d)))
    (Rs : ℕ → ℝ) (hshell : ∀ k x, R * Rs k ≤ linfDist z x → linfDist z x ≤ R * Rs (k + 1) →
      x ∈ (J : Set (Space p.d))) (εA qR Hr : ℝ) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      {g | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z (fun k => R * Rs k) εA
        (s21Unit p R z g) qR Hr} =ᵐ[i11Law p] F := by
  have : IsProbabilityMeasure (i11Law p) := (normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    HigherDimLQGMetric.addConst ω (-HigherDimLQGMetric.sphereAvg ω R z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : HigherDimLQGMetric.IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R z).neg
  obtain ⟨FD, -, hFD⟩ := hDpre.locality (i11Law p) gf hgf.isLGFPlusCont J
  obtain ⟨FE, -, hFE⟩ := hEpre.locality (i11Law p) gf hgf.isLGFPlusCont J
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (Dcomp (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (Dcomp h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ κ : ℝ, (Ecan (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (Ecan h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (Dcomp (gf h)) J q.1 q.2 =
      FD (HigherDimLQGMetric.restrictTo J (gf h)) q) ∧
    (∀ q : J × J, internal (Ecan (gf h)) J q.1 q.2 =
      FE (HigherDimLQGMetric.restrictTo J (gf h)) q)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [lcl_ae_scale p hDpre, lcl_ae_scale p hEpre, hFD, hFE] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  set s₀ : ℝ := |R| ^ (p.ξ.1 * Q p) with hs₀
  -- the contract of the field is the contract of the recentred field in the unit `|R|^{ξQ}`
  have hrecentre : ∀ h, Good h →
      (S21BShellContract (Dcomp h).toExtMetric (Ecan h).toExtMetric z (fun k => R * Rs k) εA
        (s21Unit p R z h) qR Hr ↔
      S21BShellContract (Dcomp (gf h)).toExtMetric (Ecan (gf h)).toExtMetric z (fun k => R * Rs k)
        εA s₀ qR Hr) := by
    intro h hg
    have hs := lcl_unit_recentre p R z h
    change _ ↔ S21BShellContract (Dcomp (HigherDimLQGMetric.addConst h
      (-HigherDimLQGMetric.sphereAvg h R z))).toExtMetric (Ecan (HigherDimLQGMetric.addConst h
      (-HigherDimLQGMetric.sphereAvg h R z))).toExtMetric z (fun k => R * Rs k) εA s₀ qR Hr
    rw [hg.1, hg.2.1, hs₀, ← hs, lcl_shellContract_scale_iff]
  set Ev := {g : Distribution p.d | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
    (fun k => R * Rs k) εA (s21Unit p R z g) qR Hr} with hEv
  -- null-measurability (Lemma A.8: the contract is universally measurable in the metric codes)
  have hmeas : NullMeasurableSet Ev (i11Law p) := by
    have hσ : Measurable (fun G : Distribution p.d =>
        (epi (Dcomp G), epi (Ecan G), s21Unit p R z G)) :=
      hDpre.borel.prodMk (hEpre.borel.prodMk (lcl_measurable_s21Unit p R z))
    have hpre : {G : Distribution p.d | S21BShellContract (Dcomp G).toExtMetric
        (Ecan G).toExtMetric z (fun k => R * Rs k) εA (s21Unit p R z G) qR Hr} =
        (fun G : Distribution p.d => (epi (Dcomp G), epi (Ecan G), s21Unit p R z G)) ⁻¹'
          {w : T21R5Sb.EF p.d × T21R5Sb.EF p.d × ℝ | ∑' k, ENNReal.ofReal (qR ^ k) *
            (T21R5R4Meas.excC (T21R5R4Meas.shK z (fun k => R * Rs k)) z (fun k => R * Rs k) εA k w
              + 1) ≤ ENNReal.ofReal Hr} := by
      ext G
      simp only [mem_ofPred_eq, mem_preimage]
      exact T21R5R4Meas.contract_iff _ _ z (fun k => R * Rs k) εA (s21Unit p R z G) qR Hr
    have hn := T21R5Sb.UM.preimage (T21R5R4Meas.um_contractC
      (fun k n => (T21R5R4Meas.shell_exh z (fun k => R * Rs k) k).1.1 n) z (fun k => R * Rs k) εA
      qR Hr) (i11Law p) hσ
    rw [← hpre] at hn
    exact hn.compl
  refine e24_localVersion_of_fiber p (V := J) le_rfl z hR hS Ev hmeas Good hGood ?_
  intro h h' hg hg' hrec
  have hrec' : HigherDimLQGMetric.restrictTo J (gf h) = HigherDimLQGMetric.restrictTo J (gf h') :=
    hrec
  have hsame : ∀ (A : Rule p) (FA : HigherDimLQGMetric.DistOn J → (J × J → ℝ≥0∞)),
      (∀ q : J × J, internal (A (gf h)) J q.1 q.2 = FA (HigherDimLQGMetric.restrictTo J (gf h)) q) →
      (∀ q : J × J, internal (A (gf h')) J q.1 q.2 =
        FA (HigherDimLQGMetric.restrictTo J (gf h')) q) →
      E24SameInternal (A (gf h)).toExtMetric (A (gf h')).toExtMetric J := by
    intro A FA h1 h2 x hx y hy
    have e1 := h1 (⟨x, hx⟩, ⟨y, hy⟩)
    have e2 := h2 (⟨x, hx⟩, ⟨y, hy⟩)
    rw [hrec'] at e1
    exact e1.trans e2.symm
  have hD := hsame Dcomp FD hg.2.2.1 hg'.2.2.1
  have hE := hsame Ecan FE hg.2.2.2 hg'.2.2.2
  simp only [hEv, mem_ofPred_eq]
  rw [hrecentre h hg, hrecentre h' hg',
    lcl_shellContract_iff_of_sameInternal hD hE (fun k x h1 h2 => hshell k x h1 h2)]

/-! ### 5. The certificate's clauses on the wide label domain `t21r5w2VB 5 z 64^j` -/

/-- **Clause (a) / (a″) is local on the wide label domain** (every site `z`, every level `j`): the
failure of the lower crossing of the closed cubical annulus `[ρa, ρb]·64^j`, `1/2 < ρa < ρb < 5`, in
the label unit, for the canonical rule, is a.e. equal to an event of the field on `t21r5w2VB 5 z 64^j`
modulo constants. Clause (a) of `T21R5LabelCert` is `(ρa, ρb) = (P.ρ₁', P.ρ₂')`
(`1 < P.ρ₁' < P.ρ₂' < 4`); R5′'s gap-annulus clause (a″) is `(ρS, ρX)` with `1 < ρS < ρX < 4`. -/
theorem t21r5_labelCert_local_a (p : Parameters) {Ecan : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (aG ρa ρb : ℝ) (hρa : 1 / 2 < ρa) (hab : ρa < ρb) (hρb : ρb < 5)
    (j : ℤ) (z : Space p.d) :
    ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2VB p.d 5 z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
      {g | ¬ ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρa * (64 : ℝ) ^ j →
        ρb * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (aG * s21Unit p ((64 : ℝ) ^ j) z g) ≤ (Ecan g).toExtMetric (x, y)} =ᵐ[normLGFLaw p.d] E := by
  have hQ := hE.1
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA (S01.s09_xferS11InputsA_holds p hQ hs) Ecan hcan
  have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  exact lcl_crossClause_localOn p hE.2.1 hballs aG ρa ρb hab z hR _ (t21r5w2VB_sphere 5 z hR)
    (fun x h1 h2 => t21r5w2VB_cubAnn 5 z hR hρa hρb ⟨h1, h2⟩)

/-- **Clause (b) is local on the wide label domain** (every site, every level): the failure of R3c's
thin-shell contract on the shells `64^j · Rsh k`, `1/2 < Rsh k < 5`, in the label unit, for any two
`PreStrong` rules (the canonical rule and any strong competitor), is a.e. equal to an event of the field
on `t21r5w2VB 5 z 64^j` modulo constants. -/
theorem t21r5_labelCert_local_b (p : Parameters) {Ecan Dcomp : Rule p} (hEpre : PreStrong p Ecan)
    (hDpre : PreStrong p Dcomp) (Rsh : ℕ → ℝ) (hRsh : ∀ k, 1 / 2 < Rsh k ∧ Rsh k < 5)
    (εA qR Hr : ℝ) (j : ℤ) (z : Space p.d) :
    ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2VB p.d 5 z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
      {g | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
        (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) qR Hr} =ᵐ[normLGFLaw p.d] E := by
  have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  exact lcl_shellClause_localOn p hEpre hDpre z hR _ (t21r5w2VB_sphere 5 z hR) Rsh
    (fun k x h1 h2 => t21r5w2VB_cubAnn 5 z hR (hRsh k).1 (hRsh (k + 1)).2
      ⟨by rw [mul_comm]; exact h1, by rw [mul_comm]; exact h2⟩) εA qR Hr

/-- **T3d-CertLocal: the label certificate's clauses (a), (a″) and (b) as local clauses of T3c's
engine, with their marginals.** For a canonical strong rule `Ecan` and a strong competitor `Dcomp`
with a.s. `Ecan ≤ C·Dcomp`:

* **(a), (a″)** for every failure level `pa > 0` and every closed cubical annulus `[ρa, ρb]`,
  `1/2 < ρa < ρb < 5`, a quantile `aG > 0` makes the lower crossing of `[ρa, ρb]·64^j` in the label
  unit a `T21R5W2LocalClause p 5 · pa` (`s21_labelCert_lowerCrossing`);
* **(b)** for every `1/2 ≤ r₀ < 15/4` (the bundle's `r₀ = 3`) and shortcut ratio `cR > 0`, the arm
  charge `εA > 0` and the radii `Rsh` in `(r₀, 15/4)` of `t21r5_labelShellProb_uniform_unconditional`
  are fixed first; then for every `pb > 0` a quantile `Hr` makes the thin-shell contract with
  `qR = εA/(cR + εA)` a `T21R5W2LocalClause p 5 · pb`.

`t21r5w2g_certDensityB_bundle p hcanE hE hC (B := 5)` then takes the certificate in one line:
`hmain _ _ (ha.and (ha'.and (hb.and hc))) hsum Cert himp ρm hρm`. -/
theorem t21r5_labelCert_local_ab (p : Parameters) {Ecan Dcomp : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) :
    (∀ pa : ℝ, 0 < pa → ∀ ρa ρb : ℝ, 1 / 2 < ρa → ρa < ρb → ρb < 5 → ∃ aG : ℝ, 0 < aG ∧
      T21R5W2LocalClause p 5 (fun g z j => ∀ x y : Space p.d,
        cubicalRadius (x - z) ≤ ρa * (64 : ℝ) ^ j → ρb * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (aG * s21Unit p ((64 : ℝ) ^ j) z g) ≤ (Ecan g).toExtMetric (x, y)) pa) ∧
    (∀ r₀ : ℝ, 1 / 2 ≤ r₀ → r₀ < 15 / 4 → ∀ cR : ℝ, 0 < cR →
      ∃ (εA : ℝ) (Rsh : ℕ → ℝ), 0 < εA ∧ StrictMono Rsh ∧ (∀ k, r₀ < Rsh k ∧ Rsh k < 15 / 4) ∧
        ∀ pb : ℝ, 0 < pb → ∃ Hr : ℝ, T21R5W2LocalClause p 5 (fun g z j =>
          S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
            (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) (εA / (cR + εA)) Hr)
          pb) := by
  refine ⟨fun pa hpa ρa ρb hρa hab hρb => ?_, fun r₀ hr₀ hr₀' cR hcR => ?_⟩
  · obtain ⟨aG, haG, hm⟩ := s21_labelCert_lowerCrossing p hE pa hpa ρa ρb (by linarith) hab
    exact ⟨aG, haG, hpa.le, fun j z _ => t21r5_labelCert_local_a p hcan hE aG ρa ρb hρa hab hρb j z,
      fun j z _ => hm z j⟩
  · obtain ⟨εA, Rsh, hεA, hmono, hRsh, hprob⟩ :=
      t21r5_labelShellProb_uniform_unconditional p Ecan Dcomp hcan hE hD hEC (by linarith) hr₀' hcR
    refine ⟨εA, Rsh, hεA, hmono, hRsh, fun pb hpb => ?_⟩
    obtain ⟨Hr, hHr⟩ := hprob pb hpb
    exact ⟨Hr, hpb.le, fun j z _ => t21r5_labelCert_local_b p hE.2.1 hD.2.1 Rsh
      (fun k => ⟨by linarith [(hRsh k).1], by linarith [(hRsh k).2]⟩) εA _ Hr j z,
      fun j z _ => hHr z j⟩

end PositiveQMetric

#print axioms PositiveQMetric.lcl_isCurve_of_sameInternal
#print axioms PositiveQMetric.lcl_shellExcess_scale
#print axioms PositiveQMetric.lcl_shellContract_scale_iff
#print axioms PositiveQMetric.lcl_shellContract_iff_of_sameInternal
#print axioms PositiveQMetric.lcl_crossing_iff_internal
#print axioms PositiveQMetric.lcl_crossing_iff_boundary
#print axioms PositiveQMetric.lcl_bdryCrossing_measurable
#print axioms PositiveQMetric.lcl_crossClause_localOn
#print axioms PositiveQMetric.lcl_shellClause_localOn
#print axioms PositiveQMetric.t21r5_labelCert_local_a
#print axioms PositiveQMetric.t21r5_labelCert_local_b
#print axioms PositiveQMetric.t21r5_labelCert_local_ab
