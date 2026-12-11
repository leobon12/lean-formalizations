import PositiveQMetric.S21.BadTimes
import PositiveQMetric.S18.SiteCover

/-!
# SV-21.5: the deterministic contradiction behind Lemma 13.44

Lemma 13.44, proof, paper p. 95, text lines 4997–5007 (SV-21.5 of the
blueprint). Fix `C/2 ≤ c < C`, `A_H ≥ 2a_H` and `γ = (C-c)a_H/A_H`. Let `P`
be a unit-speed constrained competitor geodesic (the macro buffered witness)
with endpoint defect `Δ < γL/128`, i.e. `E[K](P 0,P L) ≥ CL - Δ`. If every
**good** central time (outside the bad set of SV-21.2 with `α = C/2`) has a
successful site in the sense of SV-18's `SiteSuccess` — a capped annulus in
`K` with no ratio-`c` capped witness, the lower middle-crossing bound and an
outer visit interval of length `≤ A_H s` — then we reach a contradiction.

Only good times are covered: the bad set has outer measure
`≤ 10Δ/C < L/32` (SV-21.2), so the good central times have outer measure
`≥ 15L/32`. Their saving intervals form an open cover; inner regularity gives
a compact piece of measure `> 14L/32`, a finite subcover, and a disjoint
subfamily of total length `> 7L/48` (SV-18's three-fold selection). The
savings then force `Δ ≥ 7γL/48`. This replaces the paper's minimal cover and
two-coloring (SIMPLER); no measurability of the good set is needed.

The probabilistic half of Lemma 13.44 — that on the no-witness event the
coverage holds outside an event of small probability, uniformly in `c` — is
not proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- **SV-21.5, deterministic contradiction.** -/
theorem s21_no_macro_witness_of_goodTime_sites {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C c aH AH Δ : ℝ}
    (hL : 0 < L) (hC : 0 < C) (hcC2 : C / 2 ≤ c) (hcC : c < C) (haH : 0 < aH)
    (hAH2 : 2 * aH ≤ AH) (hΔ : 0 ≤ Δ)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hgeo : ConstrainedGeodesic D K P 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hnear : C * L - Δ ≤ (E.internal K (P 0, P L)).toReal)
    (hΔsmall : Δ < (C - c) * aH / AH * L / 128)
    (hsites : ∀ t ∈ Icc (L / 4) (3 * L / 4),
      t ∉ s21_badTimes E K P L
        (fun _ ha _ hb => s21_subarc_internal_ne_top D E K P hC hcomp hgeo.1 hunit ha hb)
        C (C / 2) →
      SiteSuccess D E K P L c aH AH t) : False := by
  classical
  have hAH : 0 < AH := by linarith
  have haA : aH ≤ AH := by linarith
  have hc : 0 ≤ c := by linarith
  set γ := (C - c) * aH / AH with hγdef
  have hγpos : 0 < γ := by
    have : 0 < C - c := by linarith
    positivity
  have hγC4 : γ ≤ C / 4 := by
    have h1 : aH / AH ≤ 1 / 2 := by
      rw [div_le_iff₀ hAH]; linarith
    have h2 : γ = (C - c) * (aH / AH) := by rw [hγdef]; ring
    rw [h2]
    have h3 : C - c ≤ C / 2 := by linarith
    have h4 : 0 ≤ aH / AH := by positivity
    nlinarith
  have hγC : γ ≤ C := by linarith
  have hfin := fun (a : ℝ) (ha : a ∈ Icc 0 L) (b : ℝ) (hb : b ∈ Icc 0 L) =>
    s21_subarc_internal_ne_top D E K P hC hcomp hgeo.1 hunit ha hb
  set Bad := s21_badTimes E K P L hfin C (C / 2) with hBad
  have hBadvol : volume Bad ≤ ENNReal.ofReal (5 * Δ / (C / 2)) :=
    badTimes_volume_le_of_unitSpeed D E K P hC hΔ (by linarith) hcomp hgeo.1 hunit hnear
  have hBad32 : 5 * Δ / (C / 2) ≤ L / 32 := by
    rw [div_le_iff₀ (by linarith)]
    have : Δ ≤ C * L / 512 := by
      have h1 : γ * L / 128 ≤ C / 4 * L / 128 := by
        have := mul_le_mul_of_nonneg_right hγC4 hL.le
        linarith
      linarith
    nlinarith
  -- saving intervals at every good central time
  let G : Set ℝ := Icc (L / 4) (3 * L / 4) \ Bad
  have hchoice : ∀ t : G, ∃ ab : ℝ × ℝ,
      ab.1 < t ∧ (t : ℝ) < ab.2 ∧ 0 ≤ ab.1 ∧ ab.2 ≤ L ∧
        E.internal K (P ab.1, P ab.2) ≤ ENNReal.ofReal ((C - γ) * (ab.2 - ab.1)) := by
    intro t
    obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := saving_of_siteSuccess D E K P hC hc hcC haH hAH
      hcomp hgeo hunit hcont (hsites t t.2.1 t.2.2)
    exact ⟨(α, β), h1, h2, h3, h4, h5⟩
  choose ab hab using hchoice
  let U : Set ℝ := ⋃ t : G, Ioo (ab t).1 (ab t).2
  have hUopen : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hGU : G ⊆ U := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hab ⟨x, hx⟩).1, (hab ⟨x, hx⟩).2.1⟩
  have hUvol : ENNReal.ofReal (15 * L / 32) ≤ volume U := by
    have h1 : volume (Icc (L / 4) (3 * L / 4)) ≤ volume G + volume Bad := by
      calc volume (Icc (L / 4) (3 * L / 4)) ≤ volume (G ∪ Bad) := by
            apply measure_mono
            intro x hx
            by_cases hb : x ∈ Bad
            · exact Or.inr hb
            · exact Or.inl ⟨hx, hb⟩
        _ ≤ volume G + volume Bad := measure_union_le _ _
    rw [Real.volume_Icc] at h1
    have h2 : ENNReal.ofReal (3 * L / 4 - L / 4) ≤ volume U + ENNReal.ofReal (L / 32) :=
      h1.trans (add_le_add (measure_mono hGU) (hBadvol.trans (ENNReal.ofReal_le_ofReal hBad32)))
    by_contra hlt
    push Not at hlt
    have h3 : volume U + ENNReal.ofReal (L / 32) <
        ENNReal.ofReal (15 * L / 32) + ENNReal.ofReal (L / 32) :=
      ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
    have h4 : ENNReal.ofReal (3 * L / 4 - L / 4) = ENNReal.ofReal (15 * L / 32 + L / 32) := by
      congr 1; ring
    rw [h4] at h2
    exact absurd (h2.trans_lt h3) (lt_irrefl _)
  have hlt : ENNReal.ofReal (14 * L / 32) < volume U :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) |>.trans_le hUvol
  obtain ⟨Kc, hKcU, hKc, hKcvol⟩ := hUopen.exists_lt_isCompact hlt
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun t : G => Ioo (ab t).1 (ab t).2)
    (fun _ => isOpen_Ioo) hKcU
  have hcovvol : ENNReal.ofReal (14 * L / 32) < volume (⋃ i ∈ T, Icc (ab i).1 (ab i).2) := by
    refine hKcvol.trans_le (measure_mono ?_)
    intro x hx
    have := hT hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hxi⟩ := this
    exact ⟨i, hi, Ioo_subset_Icc_self hxi⟩
  obtain ⟨T', hT'T, hdisj, hvol⟩ := exists_disjoint_interval_subfamily
    (fun i => (ab i).1) (fun i => (ab i).2) T (fun i _ => ((hab i).1.trans (hab i).2.1).le)
  have hsum : 14 * L / 32 < 3 * ∑ i ∈ T', ((ab i).2 - (ab i).1) := by
    have h1 := hcovvol.trans_le hvol
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp h1
  obtain ⟨-, hcost⟩ := disjoint_intervals_savings D E K P hC hγC hcomp hgeo.1 hunit
    (fun i => (ab i).1) (fun i => (ab i).2) T' hdisj
    (fun i _ => ((hab i).1.trans (hab i).2.1).le) (fun i _ => (hab i).2.2.2.2)
    0 L le_rfl hL.le le_rfl (fun i _ => ⟨(hab i).2.2.1, (hab i).2.2.2.1⟩)
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  rw [ENNReal.toReal_ofReal'] at hmono
  set sumLen := ∑ i ∈ T', ((ab i).2 - (ab i).1) with hsumLen
  have hS : 7 * L / 48 < sumLen := by linarith [hsum]
  have hγS : γ * (7 * L / 48) < γ * sumLen := mul_lt_mul_of_pos_left hS hγpos
  rcases le_total (C * (L - 0) - γ * sumLen) 0 with h | h
  · rw [max_eq_right h] at hmono
    nlinarith
  · rw [max_eq_left h] at hmono
    nlinarith

/-- **SV-21.5 in the buffered-witness vocabulary.** On the event that every
good central time of every unit-speed constrained competitor geodesic in `K`
has a successful site, there is no buffered witness at ratio `C - γ/128`,
`γ = (C-c)a_H/A_H`, for any `C/2 ≤ c < C`. -/
theorem s21_not_bufferedWitness_of_goodTime_sites {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) {C c aH AH s aBuf ABuf ρBuf ρEnd : ℝ}
    (hC : 0 < C) (hcC2 : C / 2 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hcover : ∀ (L : ℝ) (P : ℝ → K) (hgeo : ConstrainedGeodesic D K P 0 L)
      (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L)),
      ContinuousOn (fun t => (P t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc (L / 4) (3 * L / 4),
        t ∉ s21_badTimes E K P L
          (fun _ ha _ hb => s21_subarc_internal_ne_top D E K P hC hcomp hgeo.1 hunit ha hb)
          C (C / 2) →
        SiteSuccess D E K P L c aH AH t) :
    ¬ BufferedWitness D E K (C - (C - c) * aH / AH / 128) s aBuf ABuf ρBuf ρEnd := by
  rintro ⟨-, -, L, P, hpos, hlo, -, hgeo, hunit, hcont, hratio, -, -⟩
  have hL : 0 < L := hpos.trans_le hlo
  have hAH : 0 < AH := by linarith
  set γ := (C - c) * aH / AH with hγdef
  have hγpos : 0 < γ := by
    have : 0 < C - c := by linarith
    positivity
  have hup := s21_subarc_internal_le D E K P hC hcomp hgeo.1 hunit le_rfl hL.le le_rfl
  have hfin : E.internal K (P 0, P L) ≠ ⊤ := (hup.trans_lt ENNReal.ofReal_lt_top).ne
  set e := (E.internal K (P 0, P L)).toReal with he
  have heup : e ≤ C * L := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rw [ENNReal.toReal_ofReal (by nlinarith)] at h
    simpa using h
  have hlow : (C - γ / 128) * L < e := by
    have hγ128 : 0 ≤ C - γ / 128 := by
      have : γ ≤ C := by
        have h1 : aH / AH ≤ 1 := (div_le_one hAH).mpr (by linarith)
        have h2 : γ = (C - c) * (aH / AH) := by rw [hγdef]; ring
        rw [h2]; nlinarith
      linarith
    rw [← ENNReal.ofReal_mul hγ128, ← ENNReal.ofReal_toReal hfin] at hratio
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hratio
  exact s21_no_macro_witness_of_goodTime_sites D E K P hL hC hcC2 hcC haH hAH2
    (Δ := C * L - e) (by linarith) hcomp hgeo hunit hcont (by linarith) (by nlinarith)
    (hcover L P hgeo hunit hcont)

end PositiveQMetric

#print axioms PositiveQMetric.s21_no_macro_witness_of_goodTime_sites
#print axioms PositiveQMetric.s21_not_bufferedWitness_of_goodTime_sites
