import PositiveQMetric.S20.S20Block
import PositiveQMetric.Prelim.E24LocalVersion

/-!
# S20-L1339B: Lemma 13.39 in local form (route B, following the paper's proof)

Target: `S20NormalizedLocalDetourTemplateInput p` (`S20/S20Block.lean`), Lemma 13.39 at centre `0`
and scale `1` under field 3's template premise, with the success event determined by the field
(modulo constants) in a fixed annulus.

Paper: Lemma 13.39, p. 89–90, text 4712–4777.

This file proves the two interface steps of the paper's proof that do not depend on the
compactness argument, and reduces the target to one named hypothesis.

* **The trimming step** ("Trim at the first old-trace contact when read from the mark, and at
  the last appropriate mark contact", text 4752–4754), in a sharper form
  (`t20b_replacement_of_side`). A *side certificate* (`T20BSideCertificate`) for a geodesic
  piece `J` on `[c, e]` and a time `t` is a simple marked arc `P` from a point of the trace to a
  point of the trace whose part up to the end of the mark misses the *outgoing* trace `J[t, e]`
  and whose part from the start of the mark misses the *incoming* trace `J[c, t]`. The arc may
  touch the incoming trace arbitrarily often before the mark and the outgoing trace after it.
  Trimming `P` at its last trace contact before the mark and its first trace contact after the
  mark gives exactly the replacement of `S20LocalDetours`: ordered contacts `sm < t < sp`,
  interior off the whole old trace, the full mark, and cost at most that of `P`. Conversely every
  replacement is a side certificate (`t20b_side_of_localDetours`), so
  `T20BSideDetours ↔ S20LocalDetours` (`t20b_localDetours_iff_side`).
* **Locality through fibres** (`t20b_normalizedLocalDetourInput_of_fiber`). An event that is
  null-measurable for the pinned law and constant on the fibres of the field restricted to an
  open `V ⊆ ann 0 a b`, recentred on the unit sphere, is a.e. equal to a
  `restrictionSigma id (ann 0 a b)` event (`e24_localVersion_of_fiber`). So it suffices to
  produce such *fibre-local* events; this is the form in which the paper's local tests (actual
  internal metrics of the recentred field in the annulus) are stated.

The remaining content of Lemma 13.39 — the uniform finite detour cost over the compact class of
geodesic obstacles, as a fibre-local event of high probability — is the named hypothesis
`T20BFiberDetourTemplateInput`. It is equivalent to the target
(`t20b_fiberDetourTemplateInput_iff`): the reduction is an interface reformulation, not a proof
of the compactness core. The marks of the proof (template locality, transport, amplification by
Lemma 2.3 without union factor) are proved in `S20/S20L1339BMarks.lean`. See
`planning/reports/S20-L1339B.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

variable {d : ℕ}

/-! ### The trimming step -/

/-- **Side certificate** for the geodesic piece `J` on `[c, e]` at the time `t`, at centre `w`,
scale `r`, unit `s`, cost `K`: a simple marked arc `P : [0,1] → obox w (4r)` whose two ends lie on
the old trace, whose part up to the end `v` of the mark misses the outgoing trace `J[t, e]`, and
whose part from the start `u` of the mark misses the incoming trace `J[c, t]`. -/
def T20BSideCertificate (E D : ExtMetric (Space d)) (c₀ K s : ℝ) (w : Space d) (r : ℝ)
    (J : ℝ → Space d) (c e t : ℝ) : Prop :=
  ∃ (P : ℝ → Space d) (u v a : ℝ),
    E.IsCurve P 0 1 ∧ ContinuousOn P (Icc 0 1) ∧ InjOn P (Icc 0 1) ∧
    P 0 ∈ J '' Icc c e ∧ P 1 ∈ J '' Icc c e ∧
    (∀ σ ∈ Icc (0 : ℝ) v, P σ ∉ J '' Icc t e) ∧ (∀ σ ∈ Icc u (1 : ℝ), P σ ∉ J '' Icc c t) ∧
    MapsTo P (Icc 0 1) (obox w (4 * r)) ∧ E.len P 0 1 ≤ ENNReal.ofReal (K * s) ∧
    0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧
    E.len P u v < ENNReal.ofReal (c₀ * a) ∧ ENNReal.ofReal a < D (P u, P v)

/-- Side certificates for every relevant geodesic piece at `(w, r)`. -/
def T20BSideDetours (E D : ExtMetric (Space d)) (c₀ K s : ℝ) (w : Space d) (r : ℝ) : Prop :=
  ∀ (J : ℝ → Space d) (c e : ℝ), S20GeodesicPiece E J c e → ∀ t ∈ Ioo c e, J t ∈ obox w r →
    J c ∉ obox w (4 * r) → J e ∉ obox w (4 * r) → T20BSideCertificate E D c₀ K s w r J c e t

/-- Length is invariant under an increasing affine reparametrization. -/
theorem t20b_len_affine (E : ExtMetric (Space d)) (P : ℝ → Space d) {σ₀ L a b : ℝ}
    (hL : 0 ≤ L) (hab : a ≤ b) :
    E.len (fun τ => P (σ₀ + τ * L)) a b = E.len P (σ₀ + a * L) (σ₀ + b * L) := by
  show curveLength ((E.pt ∘ P) ∘ fun τ => σ₀ + τ * L) a b = curveLength (E.pt ∘ P) _ _
  exact curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ P) (φ := fun τ => σ₀ + τ * L) hab
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    (fun x _ y _ hxy => by
      dsimp only
      nlinarith [mul_le_mul_of_nonneg_right hxy hL])

/-- **The trimming step of Lemma 13.39.** A side certificate gives the replacement demanded by
`S20LocalDetours`: trim the marked arc at its last contact with the old trace before the mark and
at its first contact after the mark. The first contact lies on the incoming trace (the arc misses
the outgoing trace up to the mark), the second on the outgoing trace, so the contact times are
ordered around `t`; between them the arc misses the whole trace; the mark survives intact; and
the cost can only drop. -/
theorem t20b_replacement_of_side {E D : ExtMetric (Space d)} {c₀ K s : ℝ} {w : Space d} {r : ℝ}
    {J : ℝ → Space d} {c e t : ℝ} (hJc : ContinuousOn J (Icc c e)) (_ht : t ∈ Ioo c e)
    (h : T20BSideCertificate E D c₀ K s w r J c e t) :
    ∃ (R : ℝ → Space d) (sm sp u v a : ℝ), c ≤ sm ∧ sm < t ∧ t < sp ∧ sp ≤ e ∧
      E.IsCurve R 0 1 ∧ ContinuousOn R (Icc 0 1) ∧ InjOn R (Icc 0 1) ∧
      R 0 = J sm ∧ R 1 = J sp ∧ (∀ σ ∈ Ioo (0 : ℝ) 1, R σ ∉ J '' Icc c e) ∧
      MapsTo R (Icc 0 1) (obox w (4 * r)) ∧ E.len R 0 1 ≤ ENNReal.ofReal (K * s) ∧
      0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧
      E.len R u v < ENNReal.ofReal (c₀ * a) ∧ ENNReal.ofReal a < D (R u, R v) := by
  obtain ⟨P, u, v, a, hPc, hPcont, hPinj, hP0, hP1, hav1, hav2, hmaps, hlen, hu, huv, hv, ha,
    hmk1, hmk2⟩ := h
  set T : Set (Space d) := J '' Icc c e with hTdef
  have hTc : IsClosed T := (isCompact_Icc.image_of_continuousOn hJc).isClosed
  -- the mark misses the whole trace
  have hsplit : ∀ x ∈ T, x ∈ J '' Icc c t ∨ x ∈ J '' Icc t e := by
    rintro x ⟨σ, hσ, rfl⟩
    rcases le_total σ t with hσt | hσt
    · exact Or.inl ⟨σ, ⟨hσ.1, hσt⟩, rfl⟩
    · exact Or.inr ⟨σ, ⟨hσt, hσ.2⟩, rfl⟩
  have hnotT : ∀ σ ∈ Icc u v, P σ ∉ T := by
    intro σ hσ hσT
    rcases hsplit _ hσT with h1 | h2
    · exact hav2 σ ⟨hσ.1, hσ.2.trans hv.le⟩ h1
    · exact hav1 σ ⟨hu.le.trans hσ.1, hσ.2⟩ h2
  have hPu : P u ∉ T := hnotT u ⟨le_rfl, huv.le⟩
  have hPv : P v ∉ T := hnotT v ⟨huv.le, le_rfl⟩
  -- the last contact before the mark
  set S₀ : Set ℝ := Icc 0 u ∩ P ⁻¹' T with hS₀def
  have hS₀c : IsClosed S₀ :=
    (hPcont.mono (Icc_subset_Icc le_rfl (huv.trans hv).le)).preimage_isClosed_of_isClosed
      isClosed_Icc hTc
  have hS₀ne : S₀.Nonempty := ⟨0, ⟨le_rfl, hu.le⟩, hP0⟩
  have hS₀bdd : BddAbove S₀ := ⟨u, fun σ hσ => hσ.1.2⟩
  set σ₀ := sSup S₀ with hσ₀def
  have hσ₀mem : σ₀ ∈ S₀ := hS₀c.csSup_mem hS₀ne hS₀bdd
  have hσ₀0 : 0 ≤ σ₀ := hσ₀mem.1.1
  have hσ₀u : σ₀ < u := lt_of_le_of_ne hσ₀mem.1.2 (fun h => hPu (h ▸ hσ₀mem.2))
  have hafter₀ : ∀ σ ∈ Ioc σ₀ u, P σ ∉ T := by
    intro σ hσ hσT
    have : σ ≤ σ₀ := le_csSup hS₀bdd ⟨⟨hσ₀0.trans hσ.1.le, hσ.2⟩, hσT⟩
    exact absurd hσ.1 (not_lt.mpr this)
  -- the first contact after the mark
  set S₁ : Set ℝ := Icc v 1 ∩ P ⁻¹' T with hS₁def
  have hS₁c : IsClosed S₁ :=
    (hPcont.mono (Icc_subset_Icc (hu.trans huv).le le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc hTc
  have hS₁ne : S₁.Nonempty := ⟨1, ⟨hv.le, le_rfl⟩, hP1⟩
  have hS₁bdd : BddBelow S₁ := ⟨v, fun σ hσ => hσ.1.1⟩
  set σ₁ := sInf S₁ with hσ₁def
  have hσ₁mem : σ₁ ∈ S₁ := hS₁c.csInf_mem hS₁ne hS₁bdd
  have hσ₁1 : σ₁ ≤ 1 := hσ₁mem.1.2
  have hvσ₁ : v < σ₁ := lt_of_le_of_ne hσ₁mem.1.1 (fun h => hPv (h ▸ hσ₁mem.2))
  have hbefore₁ : ∀ σ ∈ Ico v σ₁, P σ ∉ T := by
    intro σ hσ hσT
    have : σ₁ ≤ σ := csInf_le hS₁bdd ⟨⟨hσ.1, hσ.2.le.trans hσ₁1⟩, hσT⟩
    exact absurd hσ.2 (not_lt.mpr this)
  -- the two contacts and their times
  obtain ⟨sm, hsm, hsmP⟩ := hσ₀mem.2
  obtain ⟨sp, hsp, hspP⟩ := hσ₁mem.2
  have hsmt : sm < t := by
    by_contra hle
    push Not at hle
    exact hav1 σ₀ ⟨hσ₀0, hσ₀u.le.trans huv.le⟩ ⟨sm, ⟨hle, hsm.2⟩, hsmP⟩
  have htsp : t < sp := by
    by_contra hle
    push Not at hle
    exact hav2 σ₁ ⟨(huv.le.trans hvσ₁.le), hσ₁1⟩ ⟨sp, ⟨hsp.1, hle⟩, hspP⟩
  -- the trimmed arc
  set L := σ₁ - σ₀ with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  set φ : ℝ → ℝ := fun τ => σ₀ + τ * L with hφdef
  have hφcont : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
  have hφmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := by
    intro τ hτ
    have h1 : 0 ≤ τ * L := mul_nonneg hτ.1 hL.le
    have h2 : τ * L ≤ L := by nlinarith [hτ.2]
    simp only [hφdef, mem_Icc]
    constructor <;> nlinarith
  have hφ0 : φ 0 = σ₀ := by simp [hφdef]
  have hφ1 : φ 1 = σ₁ := by simp [hφdef, hLdef]
  set R : ℝ → Space d := fun τ => P (φ τ) with hRdef
  set u' := (u - σ₀) / L with hu'def
  set v' := (v - σ₀) / L with hv'def
  have hφu : φ u' = u := by
    simp only [hφdef, hu'def]; rw [div_mul_cancel₀ _ hL.ne']; ring
  have hφv : φ v' = v := by
    simp only [hφdef, hv'def]; rw [div_mul_cancel₀ _ hL.ne']; ring
  have hu'0 : 0 < u' := div_pos (by linarith) hL
  have hu'v' : u' < v' := div_lt_div_of_pos_right (by linarith) hL
  have hv'1 : v' < 1 := (div_lt_one hL).mpr (by rw [hLdef]; linarith)
  refine ⟨R, sm, sp, u', v', a, hsm.1, hsmt, htsp, hsp.2, ⟨zero_le_one, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hu'0, hu'v', hv'1, ha, ?_, ?_⟩
  · exact hPc.2.comp hφcont.continuousOn hφmaps
  · exact hPcont.comp hφcont.continuousOn hφmaps
  · intro τ hτ τ' hτ' hRR
    have h := hPinj (hφmaps hτ) (hφmaps hτ') hRR
    simp only [hφdef] at h
    have : τ * L = τ' * L := by linarith
    exact mul_right_cancel₀ hL.ne' this
  · show P (φ 0) = J sm
    rw [hφ0, hsmP]
  · show P (φ 1) = J sp
    rw [hφ1, hspP]
  · intro τ hτ
    show P (φ τ) ∉ T
    have h1 : σ₀ < φ τ := by
      simp only [hφdef]; nlinarith [mul_pos hτ.1 hL]
    have h2 : φ τ < σ₁ := by
      simp only [hφdef, hLdef]; nlinarith [mul_lt_mul_of_pos_right hτ.2 hL]
    rcases le_or_gt (φ τ) u with hτu | hτu
    · exact hafter₀ _ ⟨h1, hτu⟩
    rcases le_or_gt (φ τ) v with hτv | hτv
    · exact hnotT _ ⟨hτu.le, hτv⟩
    · exact hbefore₁ _ ⟨hτv.le, h2⟩
  · exact hmaps.comp hφmaps
  · rw [show R = fun τ => P (σ₀ + τ * L) from rfl, t20b_len_affine E P hL.le zero_le_one]
    refine le_trans ?_ hlen
    show curveLength (E.pt ∘ P) _ _ ≤ curveLength (E.pt ∘ P) 0 1
    refine curveLength_mono _ ?_ ?_
    · simpa using hσ₀0
    · simpa [hLdef] using hσ₁1
  · rw [show R = fun τ => P (σ₀ + τ * L) from rfl, t20b_len_affine E P hL.le hu'v'.le]
    have e1 : σ₀ + u' * L = u := hφu
    have e2 : σ₀ + v' * L = v := hφv
    rw [e1, e2]
    exact hmk1
  · show ENNReal.ofReal a < D (P (φ u'), P (φ v'))
    rw [hφu, hφv]
    exact hmk2

/-- Side certificates at every relevant geodesic give the local detour property. -/
theorem t20b_localDetours_of_side {E D : ExtMetric (Space d)} {c₀ K s : ℝ} {w : Space d} {r : ℝ}
    (h : T20BSideDetours E D c₀ K s w r) : S20LocalDetours E D c₀ K s w r :=
  fun J c e hJ t ht h1 h2 h3 => t20b_replacement_of_side hJ.2.2.1 ht (h J c e hJ t ht h1 h2 h3)

/-- Conversely, a replacement of `S20LocalDetours` is a side certificate (its interior misses the
whole trace, and its ends are distinct trace points on the two sides of `t`, by injectivity of the
geodesic piece). So the side form loses nothing. -/
theorem t20b_side_of_localDetours {E D : ExtMetric (Space d)} {c₀ K s : ℝ} {w : Space d} {r : ℝ}
    (h : S20LocalDetours E D c₀ K s w r) : T20BSideDetours E D c₀ K s w r := by
  intro J c e hJ t ht h1 h2 h3
  obtain ⟨R, sm, sp, u, v, a, hcsm, hsmt, htsp, hspe, hRc, hRcont, hRinj, hR0, hR1, hRint, hmaps,
    hlen, hu, huv, hv, ha, hmk1, hmk2⟩ := h J c e hJ t ht h1 h2 h3
  have hinj := hJ.2.2.2.1
  have hsmI : sm ∈ Icc c e := ⟨hcsm, (hsmt.trans ht.2).le⟩
  have hspI : sp ∈ Icc c e := ⟨(ht.1.trans htsp).le, hspe⟩
  refine ⟨R, u, v, a, hRc, hRcont, hRinj, ⟨sm, hsmI, hR0.symm⟩, ⟨sp, hspI, hR1.symm⟩, ?_, ?_,
    hmaps, hlen, hu, huv, hv, ha, hmk1, hmk2⟩
  · intro σ hσ hσT
    rcases eq_or_lt_of_le hσ.1 with h0 | h0
    · subst h0
      obtain ⟨σ', hσ', hJσ'⟩ := hσT
      rw [hR0] at hJσ'
      have := hinj ⟨ht.1.le.trans hσ'.1, hσ'.2⟩ hsmI hJσ'
      linarith [hσ'.1]
    · exact hRint σ ⟨h0, hσ.2.trans_lt hv⟩
        (image_mono (Icc_subset_Icc ht.1.le le_rfl) hσT)
  · intro σ hσ hσT
    rcases eq_or_lt_of_le hσ.2 with h0 | h0
    · subst h0
      obtain ⟨σ', hσ', hJσ'⟩ := hσT
      rw [hR1] at hJσ'
      have := hinj ⟨hσ'.1, hσ'.2.trans ht.2.le⟩ hspI hJσ'
      linarith [hσ'.2]
    · exact hRint σ ⟨hu.trans_le hσ.1, h0⟩
        (image_mono (Icc_subset_Icc le_rfl ht.2.le) hσT)

/-- **The side form is exactly the local detour property.** -/
theorem t20b_localDetours_iff_side {E D : ExtMetric (Space d)} {c₀ K s : ℝ} {w : Space d}
    {r : ℝ} : S20LocalDetours E D c₀ K s w r ↔ T20BSideDetours E D c₀ K s w r :=
  ⟨t20b_side_of_localDetours, t20b_localDetours_of_side⟩

/-- The local detour property is monotone in the cost. -/
theorem t20b_localDetours_mono {E D : ExtMetric (Space d)} {c₀ K K' s : ℝ} {w : Space d} {r : ℝ}
    (hK : K ≤ K') (hs : 0 ≤ s) (h : S20LocalDetours E D c₀ K s w r) :
    S20LocalDetours E D c₀ K' s w r := by
  intro J c e hJ t ht h1 h2 h3
  obtain ⟨R, sm, sp, u, v, a, hcsm, hsmt, htsp, hspe, hRc, hRcont, hRinj, hR0, hR1, hRint, hmaps,
    hlen, hu, huv, hv, ha, hmk1, hmk2⟩ := h J c e hJ t ht h1 h2 h3
  exact ⟨R, sm, sp, u, v, a, hcsm, hsmt, htsp, hspe, hRc, hRcont, hRinj, hR0, hR1, hRint, hmaps,
    hlen.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hs)), hu, huv, hv, ha,
    hmk1, hmk2⟩

/-! ### Locality through fibres -/

/-- **Fibre-local form of Lemma 13.39 at `(0, 1)`.** A Euclidean annulus `ann 0 a b` around the
unit averaging sphere and an open determining set `V` inside it are fixed first ("The outer
determining buffer never changes", text 4777). For every failure level `ε` there are a cost `K`
and an event `Ev` that is null-measurable for the pinned law, has failure probability `≤ ε`, and
is constant on the fibres of the field restricted to `V` and recentred on the unit sphere (on a
conull set of fields); almost surely on `Ev` every relevant geodesic piece has a side certificate
of cost `≤ K`. -/
def T20BFiberDetourInput (p : Parameters) (Ecan Dcomp : Rule p) (c₀ : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∃ V : TopologicalSpace.Opens (Space p.d),
    (V : Set (Space p.d)) ⊆ ann 0 a b ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∃ Ev : Set (Distribution p.d),
      NullMeasurableSet Ev (normLGFLaw p.d) ∧ (normLGFLaw p.d).real Evᶜ ≤ ε ∧
      (∃ Good : Distribution p.d → Prop, (∀ᵐ g ∂(normLGFLaw p.d), Good g) ∧
        ∀ g g', Good g → Good g' → e24Recentered V 0 1 g = e24Recentered V 0 1 g' →
          (g ∈ Ev ↔ g' ∈ Ev)) ∧
      ∀ᵐ g ∂(normLGFLaw p.d), g ∈ Ev →
        T20BSideDetours (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ K 1 0 1

/-- The unit sphere lies in `ann 0 a b` when `a < 1 < b`. -/
theorem t20b_sphere_subset_ann {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    Metric.sphere (0 : Space d) 1 ⊆ ann 0 a b := by
  intro x hx
  have hx1 : ‖x‖ = 1 := by simpa using hx
  show a < ‖x - 0‖ ∧ ‖x - 0‖ < b
  rw [sub_zero, hx1]
  exact ⟨ha, hb⟩

/-- **Locality through fibres.** The fibre-local form gives `S20NormalizedLocalDetourInput`: the
fibre-constant null-measurable event is a.e. equal to a `restrictionSigma id (ann 0 a b)` event
(`e24_localVersion_of_fiber`, with `J = ann 0 a b ⊇ V` and the unit sphere), and side certificates
are local detours (`t20b_localDetours_of_side`). -/
theorem t20b_normalizedLocalDetourInput_of_fiber (p : Parameters) {Ecan Dcomp : Rule p} {c₀ : ℝ}
    (h : T20BFiberDetourInput p Ecan Dcomp c₀) : S20NormalizedLocalDetourInput p Ecan Dcomp c₀ := by
  obtain ⟨a, b, ha, ha1, hb1, V, hV, H⟩ := h
  refine ⟨a, b, ha, ha1.trans hb1, fun ε hε => ?_⟩
  obtain ⟨K, Ev, hEvm, hEvP, ⟨Good, hGood, hfib⟩, hinc⟩ := H ε hε
  let J : TopologicalSpace.Opens (Space p.d) := ⟨ann 0 a b, isOpen_ann 0 a b⟩
  have hVJ : V ≤ J := fun x hx => hV hx
  have hSJ : Metric.sphere (0 : Space p.d) 1 ⊆ (J : Set (Space p.d)) :=
    t20b_sphere_subset_ann ha1 hb1
  obtain ⟨F, hFm, hEF⟩ := e24_localVersion_of_fiber p hVJ 0 one_pos hSJ Ev hEvm Good hGood hfib
  refine ⟨max K 0, le_max_right _ _, F, hFm, ?_, ?_⟩
  · have hc : Evᶜ =ᵐ[normLGFLaw p.d] Fᶜ := hEF.compl
    rw [← measureReal_congr hc]
    exact hEvP
  · filter_upwards [hinc, hEF] with g hg hgF hF
    have hEv : g ∈ Ev := by
      have : (g ∈ Ev) = (g ∈ F) := hgF
      rw [this]
      exact hF
    exact t20b_localDetours_mono (le_max_left _ _) zero_le_one
      (t20b_localDetours_of_side (hg hEv))

/-- **The named hypothesis of this file** (the template form of `T20BFiberDetourInput`): for the
canonical, strong, normalized rule against every strong competitor, at every optimal constant,
under a positive-probability strict-discrepancy template `τ` (Lemma 13.39's premise, text 4712),
at every mark ratio above the template's ratio. Same premise as S20-Block's
`S20NormalizedLocalDetourTemplateInput`. -/
def T20BFiberDetourTemplateInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, Interfaces.I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ) →
        ∀ c₀ : ℝ, ((τ.2.2.1 : ℚ) : ℝ) < c₀ → T20BFiberDetourInput p Ecan Dcomp c₀

/-- **Target, CONDITIONAL** on `T20BFiberDetourTemplateInput`: Lemma 13.39 at `(0, 1)` as an
annulus-local event under field 3's template premise. -/
theorem t20b_normalizedLocalDetourTemplateInput_holds (p : Parameters)
    (h : T20BFiberDetourTemplateInput p) : S20NormalizedLocalDetourTemplateInput p :=
  fun Ecan hCan hE hNorm Dcomp hD C hopt τ hτ c₀ hc₀ =>
    t20b_normalizedLocalDetourInput_of_fiber p (h Ecan hCan hE hNorm Dcomp hD C hopt τ hτ c₀ hc₀)

/-! ### The fibre-local form loses nothing -/

/-- Events of the field modulo constants in `V` are constant on the fibres of the recentred
restriction to `V`, for any recentring sphere: mean-zero pairings do not see the constant. -/
theorem t20b_fiber_const_of_restrictionSigma {V : TopologicalSpace.Opens (Space d)}
    {G : Set (Distribution d)}
    (hG : MeasurableSet[restrictionSigma (id : Distribution d → Distribution d) (V : Set (Space d))] G)
    (z : Space d) (ρ : ℝ) {g g' : Distribution d}
    (h : e24Recentered V z ρ g = e24Recentered V z ρ g') : g ∈ G ↔ g' ∈ G := by
  obtain ⟨S, -, rfl⟩ := hG
  have hfun : (fun ψ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ (V : Set (Space d))} =>
      (id g : Distribution d) ψ.1.1) = fun ψ => (id g' : Distribution d) ψ.1.1 := by
    funext ψ
    have h1 := congrArg (fun T => T (testOnOf V ψ.1.1 ψ.2)) h
    simp only [e24Recentered, restrictTo_testOnOf, addConst_apply_testRd0] at h1
    exact h1
  simp only [Set.mem_preimage, hfun]

/-- **Necessity.** The normalized local detour input gives the fibre-local form (with `V` its own
annulus, enlarged to contain the unit sphere), so the named hypothesis of this file is no stronger
than the target. -/
theorem t20b_fiber_of_normalizedLocalDetourInput (p : Parameters) {Ecan Dcomp : Rule p} {c₀ : ℝ}
    (h : S20NormalizedLocalDetourInput p Ecan Dcomp c₀) : T20BFiberDetourInput p Ecan Dcomp c₀ := by
  obtain ⟨a, b, ha, hab, H⟩ := h
  refine ⟨min a (1 / 2), max b 2, lt_min ha (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _),
    ⟨ann 0 a b, isOpen_ann 0 a b⟩, ?_, fun ε hε => ?_⟩
  · intro x hx
    exact ⟨(min_le_left _ _).trans_lt hx.1, hx.2.trans_le (le_max_left _ _)⟩
  · obtain ⟨K, -, G, hGm, hGP, hinc⟩ := H ε hε
    have hGamb : MeasurableSet G :=
      restrictionSigma_le_ambient (h := (id : Distribution p.d → Distribution p.d)) measurable_id
        _ _ hGm
    refine ⟨K, G, hGamb.nullMeasurableSet, hGP,
      ⟨fun _ => True, ae_of_all _ (fun _ => trivial),
        fun g g' _ _ hgg' => t20b_fiber_const_of_restrictionSigma hGm 0 1 hgg'⟩, ?_⟩
    filter_upwards [hinc] with g hg hG using t20b_side_of_localDetours (hg hG)

/-- **The named hypothesis is equivalent to the target.** -/
theorem t20b_fiberDetourTemplateInput_iff (p : Parameters) :
    T20BFiberDetourTemplateInput p ↔ S20NormalizedLocalDetourTemplateInput p :=
  ⟨t20b_normalizedLocalDetourTemplateInput_holds p,
    fun h Ecan hCan hE hNorm Dcomp hD C hopt τ hτ c₀ hc₀ =>
      t20b_fiber_of_normalizedLocalDetourInput p (h Ecan hCan hE hNorm Dcomp hD C hopt τ hτ c₀ hc₀)⟩

/-! ### Amplification from Lemma 2.3 without the union factor -/

open HigherDimLFPP (Rd) in
/-- **Lemma 2.3 for "every trial fails"**, with no union factor: annulus-local events at scales
separated by `2^{-L}`, each of probability at most `q`, all occur with probability at most
`q^{n/p}`. Unlike the counting form (`annular_bad_event_count`, `s20_block_all_fail`, factor
`2^n`), this amplifies an event of arbitrarily small positive success probability `1 - q`: the
paper's "Amplify local marked configurations … as in Lemma 13.28" (text 4748) for a strict local
mark of positive probability, once the mark event is local (Lemma 13.39's premise, text 4712). -/
theorem t20b_all_fail_le {d : ℕ} (hd : 1 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Rd d) (z : ℕ → Rd d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) → (∀ i, ‖z i - x‖ ≤ κ * r i) →
      ∀ (n : ℕ) (U : Fin n → Set (Rd d)) (F : Fin n → Set Ω),
      (∀ i, U i ⊆ ann (z i) (a * r i) (b * r i)) →
      (∀ i, MeasurableSet[restrictionSigma h (U i)] (F i)) →
      ∀ q : ℝ, 0 ≤ q → (∀ i, P.real (F i) ≤ q) →
      P {ω | ∀ i, ω ∈ F i} ≤ ENNReal.ofReal (q ^ ((n : ℝ) / p)) := by
  classical
  obtain ⟨κ, hκ, L, hL⟩ := annular_bounded_shifted hd ha hab hp
  refine ⟨κ, hκ, L, ?_⟩
  intro Ω _ P _ h hh x z r hpos hstep hz n U F hU hF q hq hFq
  have hb := blockBound_bad_intersection P (fun i => restrictionSigma h (U i))
    (fun i => restrictionSigma_le_ambient hh.measurable (U i)) (by linarith) hq
    (fun G hGm hG01 => hL P h hh x z r hpos hstep hz n U G hU hGm hG01) F hF hFq Finset.univ
  simp only [Finset.mem_univ, true_implies, Finset.card_univ, Fintype.card_fin] at hb
  rw [← ofReal_measureReal (μ := P) (s := {ω | ∀ i, ω ∈ F i})]
  exact ENNReal.ofReal_le_ofReal hb

/-- The amplified failure tends to zero: for `0 ≤ q < 1` and `p > 0`, `q^{n/p} ≤ ε` for large `n`. -/
theorem t20b_exists_trials {q p ε : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hp : 0 < p) (hε : 0 < ε) :
    ∃ n : ℕ, q ^ ((n : ℝ) / p) ≤ ε := by
  rcases eq_or_lt_of_le hq with h0 | h0
  · subst h0
    refine ⟨1, ?_⟩
    rw [Real.zero_rpow (by positivity)]
    exact hε.le
  · have ht : Filter.Tendsto (fun n : ℕ => (q ^ (1 / p)) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq _)
        (Real.rpow_lt_one hq hq1 (by positivity))
    obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
    refine ⟨n, ?_⟩
    rw [div_eq_mul_one_div, mul_comm, Real.rpow_mul hq, Real.rpow_natCast]
    exact hn

end PositiveQMetric

#print axioms PositiveQMetric.t20b_replacement_of_side
#print axioms PositiveQMetric.t20b_localDetours_iff_side
#print axioms PositiveQMetric.t20b_localDetours_mono
#print axioms PositiveQMetric.t20b_normalizedLocalDetourInput_of_fiber
#print axioms PositiveQMetric.t20b_normalizedLocalDetourTemplateInput_holds
#print axioms PositiveQMetric.t20b_fiber_of_normalizedLocalDetourInput
#print axioms PositiveQMetric.t20b_fiberDetourTemplateInput_iff
#print axioms PositiveQMetric.t20b_all_fail_le
#print axioms PositiveQMetric.t20b_exists_trials
