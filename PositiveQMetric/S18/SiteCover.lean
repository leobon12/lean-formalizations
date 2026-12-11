import PositiveQMetric.S18.SiteParent

/-!
# SV-18.4/SV-18.5: successful sites at every central point exclude a buffered witness

Lemma 13.29, proof, paper text lines 4199–4222 (PDF p. 79): "Annular
concentration and the span envelopes cover the central half of every
buffered macroscopic witness by successful outer visit intervals … Select a
finite … interval cover … contradicting a buffered witness at threshold
`C₀ - γ(c)/8`."

`SiteSuccess` is the literal deterministic content of a successful outer
visit at a central time `t`: an inner visit `ρ(P t - z) < r/2`, the closed
capped constraint inside `K`, failure of the literal `CappedWitness`
at `(z,r,c,s,AH)`, the lower crossing bound `A(x,y) ≥ aH s` across the
middle shell `{ρ=r} → {ρ=2r}`, and an outer visit interval `(α,β) ∋ t`
of length `≤ AH s` inside which the path reaches radius `3r` after `t`.

`not_buffered_of_site_cover`: if every central time has a successful site,
the constrained `B[K]` endpoint distance of the unit-speed `A[K]`-geodesic is
at most `(C₀-γ/6)L`, `γ = (C₀-c)aH/AH`, so the buffered ratio `C₀-γ/8`
fails. Compactness of the central half gives the finite cover; no
measurability of the choice of sites is needed (the statement is pointwise).
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- A successful outer visit at the central time `t` of the path `P`. -/
def SiteSuccess {d : ℕ} (A B : ExtMetric (Space d)) (K : Set (Space d))
    (P : ℝ → K) (L c aH AH t : ℝ) : Prop :=
  ∃ (z : Space d) (r s α β : ℝ), 0 < r ∧ 0 ≤ s ∧
    cappedConstraint z r ⊆ K ∧ ¬ CappedWitness A B z r c s AH ∧
    MiddleShellLowerCrossing A z r (aH * s) ∧
    0 ≤ α ∧ α < t ∧ t < β ∧ β ≤ L ∧ β - α ≤ AH * s ∧
    cubicalRadius ((P t : Space d) - z) < r / 2 ∧
    ∃ t' ∈ Icc t β, 3 * r ≤ cubicalRadius ((P t' : Space d) - z)

/-- One successful site gives an outer visit interval with the proportional
saving of SV-18.4. -/
theorem saving_of_siteSuccess {d : ℕ} (A B : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C c aH AH t : ℝ}
    (hC : 0 < C) (hc : 0 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH : 0 < AH)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hgeo : ConstrainedGeodesic A K P 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hsite : SiteSuccess A B K P L c aH AH t) :
    ∃ α β : ℝ, α < t ∧ t < β ∧ 0 ≤ α ∧ β ≤ L ∧
      B.internal K (P α, P β) ≤
        ENNReal.ofReal ((C - (C - c) * aH / AH) * (β - α)) := by
  obtain ⟨z, r, s, α, β, hr, hs, hKzr, hno, hcross, hα, hαt, htβ, hβL, hspan, hvisit,
    t', ht', hfar⟩ := hsite
  have hcontf : ContinuousOn (fun τ => cubicalRadius ((P τ : Space d) - z)) (Icc t β) :=
    (continuous_cubicalRadius.comp_continuousOn
      ((hcont.mono (Icc_subset_Icc (hα.trans hαt.le) hβL)).sub continuousOn_const))
  obtain ⟨tin, u, v, tout, httin, htinu, huv, hvout, houtβ, hfin, hfout, hfu, hfv,
    hparent, hmid⟩ := exists_parent_and_middle hr hcontf hvisit ⟨t', ht', hfar⟩
  have h0tin : 0 ≤ tin := hα.trans (hαt.le.trans httin)
  have hmiddle := middle_le_of_not_capped A B K P hgeo hunit hcont hKzr hr hc h0tin htinu
    huv hvout (houtβ.trans hβL) hfin hfout hfu hfv hparent hmid
    (by linarith) hno
  have hcrossuv : aH * s ≤ v - u := by
    have hA : ENNReal.ofReal (aH * s) ≤ A ((P u : Space d), (P v : Space d)) :=
      hcross _ _ hfu hfv
    have hlen : A.len (fun τ => (P τ : Space d)) u v = ENNReal.ofReal (v - u) :=
      curveLength_of_hasUnitSpeedOn hunit ⟨h0tin.trans htinu.le, (huv.trans hvout).le.trans
        (houtβ.trans hβL)⟩ ⟨(h0tin.trans htinu.le).trans huv.le, hvout.le.trans (houtβ.trans hβL)⟩
    have hle : A ((P u : Space d), (P v : Space d)) ≤ ENNReal.ofReal (v - u) :=
      hlen ▸ A.le_len (fun τ => (P τ : Space d)) huv.le
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr huv.le)).mp (hA.trans hle)
  refine ⟨α, β, hαt, htβ, hα, hβL, ?_⟩
  exact outer_interval_saving A B K P hC hc hcC haH hAH hs hcomp hgeo.1 hunit hα
    (hαt.le.trans (httin.trans htinu.le)) huv.le (hvout.le.trans houtβ) hβL hmiddle
    hcrossuv hspan

/-- SV-18.4/SV-18.5: if every central time of a unit-speed `A[K]`-geodesic has
a successful site, then `B[K](P 0, P L) ≤ (C₀ - γ/6)L`. -/
theorem central_bound_of_site_cover {d : ℕ} (A B : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C c aH AH : ℝ} (hL : 0 ≤ L)
    (hC : 0 < C) (hc : 0 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH : 0 < AH)
    (haA : aH ≤ AH)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hgeo : ConstrainedGeodesic A K P 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hsites : ∀ t ∈ Icc (L / 4) (3 * L / 4), SiteSuccess A B K P L c aH AH t) :
    B.internal K (P 0, P L) ≤
      ENNReal.ofReal ((C - (C - c) * aH / AH / 6) * L) := by
  classical
  set γ := (C - c) * aH / AH with hγdef
  have hγ0 : 0 ≤ γ := by positivity
  have hγC : γ ≤ C := by
    have h1 : aH / AH ≤ 1 := (div_le_one hAH).mpr haA
    have h2 : (C - c) * aH / AH = (C - c) * (aH / AH) := by ring
    rw [hγdef, h2]
    nlinarith
  have hchoice : ∀ t : Icc (L / 4) (3 * L / 4), ∃ ab : ℝ × ℝ,
      ab.1 < t ∧ (t : ℝ) < ab.2 ∧ 0 ≤ ab.1 ∧ ab.2 ≤ L ∧
        B.internal K (P ab.1, P ab.2) ≤ ENNReal.ofReal ((C - γ) * (ab.2 - ab.1)) := by
    intro t
    obtain ⟨α, β, h1, h2, h3, h4, h5⟩ :=
      saving_of_siteSuccess A B K P hC hc hcC haH hAH hcomp hgeo hunit hcont (hsites t t.2)
    exact ⟨(α, β), h1, h2, h3, h4, h5⟩
  choose ab hab using hchoice
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (L / 4) (3 * L / 4) => Ioo (ab t).1 (ab t).2) (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hab ⟨x, hx⟩).1, (hab ⟨x, hx⟩).2.1⟩)
  have hcover : Icc (L / 4) (3 * L / 4) ⊆
      ⋃ i ∈ T, Icc (ab i).1 (ab i).2 := by
    intro x hx
    have := hT hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hxi⟩ := this
    exact ⟨i, hi, Ioo_subset_Icc_self hxi⟩
  have hcost := central_cover_savings A B K P hL hC hγ0 hγC hcomp hgeo.1 hunit
    (fun i => (ab i).1) (fun i => (ab i).2) T
    (fun i _ => ((hab i).1.trans (hab i).2.1).le)
    (fun i _ => ⟨(hab i).2.2.1, (hab i).2.2.2.1⟩)
    (fun i _ => (hab i).2.2.2.2) hcover
  exact hcost

/-- SV-18.5, the deterministic contradiction on the coverage event: a
buffered witness path at ratio `C₀ - γ/8` cannot have a successful site at
every central time. -/
theorem not_buffered_of_site_cover {d : ℕ} (A B : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C c aH AH : ℝ} (hL : 0 ≤ L)
    (hC : 0 < C) (hc : 0 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH : 0 < AH)
    (haA : aH ≤ AH)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hgeo : ConstrainedGeodesic A K P 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hsites : ∀ t ∈ Icc (L / 4) (3 * L / 4), SiteSuccess A B K P L c aH AH t) :
    ¬ ENNReal.ofReal (C - (C - c) * aH / AH / 8) * ENNReal.ofReal L <
        B.internal K (P 0, P L) := by
  intro hlt
  have hcost := central_bound_of_site_cover A B K P hL hC hc hcC haH hAH haA hcomp hgeo
    hunit hcont hsites
  have hγ0 : 0 ≤ (C - c) * aH / AH := by
    have : 0 ≤ C - c := by linarith
    positivity
  have hγC : (C - c) * aH / AH ≤ C := by
    have h1 : aH / AH ≤ 1 := (div_le_one hAH).mpr haA
    have h2 : (C - c) * aH / AH = (C - c) * (aH / AH) := by ring
    rw [h2]
    nlinarith
  rw [← ENNReal.ofReal_mul (by linarith)] at hlt
  have hle : ENNReal.ofReal ((C - (C - c) * aH / AH / 6) * L) ≤
      ENNReal.ofReal ((C - (C - c) * aH / AH / 8) * L) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  exact (not_lt_of_ge (hcost.trans hle)) hlt

/-- SV-18.5 in the literal buffered-witness vocabulary: on the event that
every central time of *every* buffered witness path has a successful site,
there is no buffered witness at ratio `C₀ - γ/8`. -/
theorem not_bufferedWitness_of_site_cover {d : ℕ} (A B : ExtMetric (Space d))
    (K : Set (Space d)) {C c aH AH s aBuf ABuf ρBuf ρEnd : ℝ}
    (hC : 0 < C) (hc : 0 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH : 0 < AH)
    (haA : aH ≤ AH)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hcover : ∀ (L : ℝ) (P : ℝ → K), ConstrainedGeodesic A K P 0 L →
      HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc (L / 4) (3 * L / 4), SiteSuccess A B K P L c aH AH t) :
    ¬ BufferedWitness A B K (C - (C - c) * aH / AH / 8) s aBuf ABuf ρBuf ρEnd := by
  rintro ⟨-, -, L, P, hpos, hlo, -, hgeo, hunit, hcont, hratio, -, -⟩
  exact not_buffered_of_site_cover A B K P (by nlinarith) hC hc hcC haH hAH haA hcomp hgeo
    hunit hcont (hcover L P hgeo hunit) hratio

end PositiveQMetric

#print axioms PositiveQMetric.saving_of_siteSuccess
#print axioms PositiveQMetric.central_bound_of_site_cover
#print axioms PositiveQMetric.not_buffered_of_site_cover
#print axioms PositiveQMetric.not_bufferedWitness_of_site_cover
