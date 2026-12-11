import PositiveQMetric.S21.GoodTimeSlack
import PositiveQMetric.S21.UniformWitness

/-!
# SV-21.3: the competitor span envelope from a canonical envelope event

Blueprint SV-21.3: "For envelopes put `q = ε/(c_g+ε)` and iterate the additive
recurrence … Apply the drift argument in 13.14 with this value of `q` … The proof
never uses `Δ`; it applies simultaneously at every good time on the common
annular environment event."

The common annular environment is a property of the canonical metric `E` alone:
`S21SiteSlackEnvelope` (at a site `z` and radius `r`: a nested chain of canonical
connector annuli with core costs `m_k` around `z`, from an outer box of radius
`≤ ρ_top` down to the cube of radius `3r`, whose finite core envelope plus the
terminal term `q^N L_max` is at most `A_H s_r(z)`), and `S21PointSlackEnvelope`
(all sites within `r/2` of a point). The **density** of these events over the
window levels, at every point simultaneously, is the canonical drift statement of
Lemma 13.14 at coefficient `q` (`S21CanonicalSlackDensity`); it involves no
competitor.

* `s21_spanGood_of_slackEnvelope`: deterministic: at a good time `t` of a
  unit-speed competitor path of length `≤ L_max` whose endpoints are outside the
  top boxes, the canonical event at `(P t, r)` gives `SpanGood` at radius `r`;
* `s21_competitor_envelope_of_canonical`: the competitor span envelope at all good
  times away from the endpoints, outside the failure of the canonical density.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S15

/-- The canonical slack envelope at the site `z` and radius `r`: a nested chain of
canonical connector annuli with core costs around some centre `c` (a grid point
near `z` in Lemma 13.14's construction), whose innermost cube contains the cube
`{ρ(· - z) ≤ 3r}` and whose top outer box lies in the box of radius `ρ_top` about
`z`, with envelope `≤ A_H s_r(z)`. -/
def S21SiteSlackEnvelope {d : ℕ} (E : ExtMetric (Space d)) (K : Set (Space d))
    (s : ℝ → Space d → ℝ) (C α ε outerRatio AH Lmax ρtop : ℝ) (z : Space d) (r : ℝ) : Prop :=
  ∃ (c : Space d) (radius : ℕ → ℝ) (buffer : ℕ → Set (Space d)) (m : ℕ → ℝ) (N : ℕ),
    (∀ k, 0 < radius k) ∧ (∀ k, outerRatio * radius (k + 1) ≤ radius k) ∧
    (∀ y : Space d, cubicalRadius (y - z) ≤ 3 * r → y ∈ HigherDimLFPP.DGZ.cbox c (radius N)) ∧
    HigherDimLFPP.DGZ.obox c (outerRatio * radius 0) ⊆ HigherDimLFPP.DGZ.obox z ρtop ∧
    (∀ k, buffer k ⊆ K) ∧ (∀ k, 0 ≤ m k) ∧
    (∀ k < N, S21SlackArmAnnulus E (HigherDimLFPP.DGZ.cbox c (radius k))
      (HigherDimLFPP.DGZ.obox c (outerRatio * radius k))
      ((HigherDimLFPP.DGZ.cbox c (outerRatio * radius k) \
        HigherDimLFPP.DGZ.obox c (radius k)) ∩ K) (buffer k) (ε / C) (m k)) ∧
    (ε / (C - α + ε)) ^ N * Lmax +
      ∑ k ∈ Finset.range N, (ε / (C - α + ε)) ^ (N - 1 - k) * (m k / (C - α + ε)) ≤
        AH * s r z

/-- The canonical slack envelope at every site within `r/2` of the point `x`. -/
def S21PointSlackEnvelope {d : ℕ} (E : ExtMetric (Space d)) (K : Set (Space d))
    (s : ℝ → Space d → ℝ) (C α ε outerRatio AH Lmax ρtop : ℝ) (x : Space d) (r : ℝ) : Prop :=
  ∀ z : Space d, cubicalRadius (x - z) < r / 2 →
    S21SiteSlackEnvelope E K s C α ε outerRatio AH Lmax ρtop z r

theorem s21_le_visitSpan {X : Type*} {P : ℝ → X} {L : ℝ} {S : Set X} {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ visitTimes P L S) (h₂ : t₂ ∈ visitTimes P L S) :
    t₂ - t₁ ≤ visitSpan P L S := by
  classical
  have hne : (visitTimes P L S).Nonempty := ⟨t₁, h₁⟩
  unfold visitSpan
  rw [if_pos hne]
  have hA : t₂ ≤ sSup (visitTimes P L S) := le_csSup (visitTimes_bddAbove P L S) h₂
  have hB : sInf (visitTimes P L S) ≤ t₁ := csInf_le (visitTimes_bddBelow P L S) h₁
  linarith

/-- **SV-21.3, span envelope at a good time** (deterministic). -/
theorem s21_spanGood_of_slackEnvelope {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) (s : ℝ → Space d → ℝ)
    {L Lmax C α ε outerRatio AH ρtop t r : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hratio : 1 < outerRatio) (hr : 0 < r)
    (hLmax : L ≤ Lmax)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (ht : t ∈ Icc 0 L)
    (hgood : t ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (hfar : ∀ z : Space d, cubicalRadius ((P t : Space d) - z) < r / 2 →
      (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox z ρtop ∧
      (P L : Space d) ∉ HigherDimLFPP.DGZ.obox z ρtop)
    (hev : S21PointSlackEnvelope E K s C α ε outerRatio AH Lmax ρtop (P t : Space d) r) :
    SpanGood s AH (fun τ => (P τ : Space d)) L (P t) r := by
  intro z hz t₁ ht₁ t₂ ht₂ h₁ h₂
  obtain ⟨c, radius, buffer, m, N, hrad, hnest, hN, htop, hbufK, hm, hsucc, henv⟩ := hev z hz
  have hanti : ∀ k, radius k ≤ radius 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 : radius (k + 1) ≤ outerRatio * radius (k + 1) := by nlinarith [(hrad (k + 1)).le]
      exact (h1.trans (hnest k)).trans ih
  have hobox : ∀ k, HigherDimLFPP.DGZ.obox c (outerRatio * radius k) ⊆
      HigherDimLFPP.DGZ.obox z ρtop := by
    intro k y hy
    apply htop
    intro i
    have h1 : outerRatio * radius k ≤ outerRatio * radius 0 :=
      mul_le_mul_of_nonneg_left (hanti k) (by linarith)
    exact (hy i).trans_le h1
  have hτin : (P t : Space d) ∈ HigherDimLFPP.DGZ.cbox c (radius (0 + N)) := by
    rw [zero_add]
    apply hN
    have : cubicalRadius ((P t : Space d) - z) < r / 2 := hz
    linarith
  have hbound := s21_goodTime_nested_slack_bound D E K P hC hα hε hratio hCE hP hunit
    hambient ht hgood c radius hrad hnest buffer hbufK m hm 0 N
    (fun j hj => by rw [zero_add]; exact hsucc j hj)
    (fun j hj => by
      rw [zero_add]
      exact ⟨fun h => (hfar z hz).1 (hobox j h), fun h => (hfar z hz).2 (hobox j h)⟩)
    hτin
  simp only [zero_add] at hbound
  have hq : 0 ≤ ε / (C - α + ε) := div_nonneg hε (by linarith)
  have hvis : t₂ - t₁ ≤ visitSpan (fun t => (P t : Space d)) L
      (HigherDimLFPP.DGZ.cbox c (radius N)) :=
    s21_le_visitSpan ⟨ht₁, hN _ h₁⟩ ⟨ht₂, hN _ h₂⟩
  have hLL : (ε / (C - α + ε)) ^ N * L ≤ (ε / (C - α + ε)) ^ N * Lmax :=
    mul_le_mul_of_nonneg_left hLmax (pow_nonneg hq N)
  linarith

/-- The canonical density of the slack-envelope events (the drift argument of
Lemma 13.14 at coefficient `q = ε/(C-α+ε)`, for the canonical connector cores):
outside probability `Cs e^{-as|Win(ε,R)|}`, at every point of `K_{0,R}`, at most a
sixteenth of the window levels lack the canonical slack envelope, with terminal
budget `L_max = A·S` (`S` the macro unit) and top boxes of radius `ρ R`. -/
def S21CanonicalSlackDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ)
    (C α ε outerRatio AH : ℝ) : Prop :=
  ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
    η < 1 / 64 →
    P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        16 * {j ∈ HigherDimLQGMetric.scaleWin η R | ¬ S21PointSlackEnvelope (E ω)
          (cappedConstraint (0 : Space d) R) (fun r z => s r z ω) C α ε outerRatio AH
          (A * S R ω) (ρ * R) x ((64 : ℝ) ^ j)}.ncard ≤
            (HigherDimLQGMetric.scaleWin η R).ncard}
      ≤ ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard))

/-- **SV-21.3, the competitor span envelope at good times away from the
endpoints**, from the canonical density (no competitor-dependent environment). -/
theorem s21_competitor_envelope_of_canonical {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (S : ℝ → Ω → ℝ) {C α ε outerRatio AH : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P E s S C α ε outerRatio AH)
    {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) :
    ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 →
      (∀ j ∈ HigherDimLQGMetric.scaleWin η R, (64 : ℝ) ^ j / 2 ≤ ρ * R) →
      P {ω | ¬ ((∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) →
          ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
          L ≤ A * S R ω →
          ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
          HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
          ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
          ∀ t ∈ Icc 0 L, S21GoodTime (E ω) (cappedConstraint (0 : Space d) R) Q L C α t →
            2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) →
            2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q L : Space d)) →
            16 * {j ∈ HigherDimLQGMetric.scaleWin η R |
              ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
                ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin η R).ncard)}
        ≤ ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  obtain ⟨Cs, as, has, hS⟩ := hcan A ρ hA hρ
  refine ⟨Cs, as, has, fun R hR η hη0 hη1 hsmall => ?_⟩
  refine (measure_mono ?_).trans (hS R hR η hη0 hη1)
  intro ω hω
  simp only [mem_setOf_eq] at hω ⊢
  intro hcanω
  apply hω
  intro hcomp L Q hL hgeo hunit hcont t ht hgoodT hfar0 hfarL
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  have hnotbad : t ∉ s21_badTimes (E ω) (cappedConstraint (0 : Space d) R) Q L
      (fun _ hx _ hy => s21_subarc_internal_ne_top (D ω) (E ω) _ Q hC hcomp hgeo.1 hunit
        hx hy) C α := by
    rintro ⟨a, b, ha, hat, htb, hb, hlt⟩
    have := hgoodT a b ha hat htb hb
    linarith
  have hsub : {j ∈ HigherDimLQGMetric.scaleWin η R |
      ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)} ⊆
      {j ∈ HigherDimLQGMetric.scaleWin η R | ¬ S21PointSlackEnvelope (E ω)
        (cappedConstraint (0 : Space d) R) (fun r z => s r z ω) C α ε outerRatio AH
        (A * S R ω) (ρ * R) (Q t : Space d) ((64 : ℝ) ^ j)} := by
    rintro j ⟨hjW, hbad⟩
    refine ⟨hjW, fun hev => hbad ?_⟩
    have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    refine s21_spanGood_of_slackEnvelope (D ω) (E ω) _ Q (fun r z => s r z ω) hC hα hε hratio
      hr hL hcomp hgeo.1 hunit hcont ht hnotbad ?_ hev
    intro z hz
    have hjs := hsmall j hjW
    have hfar (y : Space d) (hy : 2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - y)) :
        y ∉ HigherDimLFPP.DGZ.obox z (ρ * R) := by
      intro hyz
      have h1 : cubicalRadius (y - z) < ρ * R := by
        have hcr : cubicalRadius (y - z) = ‖fun i : Fin d => (y - z) i‖ := rfl
        rw [hcr]
        have hRpos : 0 < ρ * R := by positivity
        refine (pi_norm_lt_iff hRpos).mpr fun i => ?_
        simpa [Real.norm_eq_abs] using hyz i
      have h2 := cubicalRadius_sub_le ((Q t : Space d)) z y
      have h3 := cubicalRadius_sub_comm y z
      linarith
    exact ⟨hfar _ hfar0, hfar _ hfarL⟩
  have h1 := Set.ncard_le_ncard hsub (hWfin.subset fun j hj => hj.1)
  have h2 := hcanω (Q t : Space d) (Q t).2
  omega

/-- **The site slack envelope from S15's intrinsic cores**: with slack
`m_k = u_k·Y_k + δ_k`, `Y_k` S15's `localCoreExcess` of the canonical metric on
the annulus `k` (arms and connectors in the closed annulus `cbox(outerRatio·r_k) \\ obox(r_k)`, buffer `U_k`), the slack events
hold (`s21_slackArm_of_localCoreExcess`), so the site envelope reduces to the
numerical core-envelope inequality. -/
theorem s21_siteSlackEnvelope_of_cores {d : ℕ} (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (K : Set (Space d)) (s : ℝ → Space d → ℝ) {C α ε outerRatio AH Lmax ρtop r : ℝ}
    (hC : 0 < C) (z c : Space d) (radius : ℕ → ℝ) (U : ℕ → Set (Space d)) (u δ : ℕ → ℝ)
    (N : ℕ) (hrad : ∀ k, 0 < radius k) (hnest : ∀ k, outerRatio * radius (k + 1) ≤ radius k)
    (hcube : ∀ y : Space d, cubicalRadius (y - z) ≤ 3 * r →
      y ∈ HigherDimLFPP.DGZ.cbox c (radius N))
    (htop : HigherDimLFPP.DGZ.obox c (outerRatio * radius 0) ⊆ HigherDimLFPP.DGZ.obox z ρtop)
    (hUK : ∀ k, U k ⊆ K)
    (harm : ∀ k, (HigherDimLFPP.DGZ.cbox c (outerRatio * radius k) \
        HigherDimLFPP.DGZ.obox c (radius k)) ∩ K ⊆ U k)
    (hu : ∀ k, 0 < u k) (hδ : ∀ k, 0 < δ k)
    (hfin : ∀ k < N, localCoreExcess (localRho E (U k))
      ((HigherDimLFPP.DGZ.cbox c (outerRatio * radius k) \
        HigherDimLFPP.DGZ.obox c (radius k)) ∩ K) (HigherDimLFPP.DGZ.cbox c (radius k))
      (HigherDimLFPP.DGZ.obox c (outerRatio * radius k)) (ε / C) (u k) ≠ ⊤)
    (henv : (ε / (C - α + ε)) ^ N * Lmax +
      ∑ k ∈ Finset.range N, (ε / (C - α + ε)) ^ (N - 1 - k) *
        ((u k * (localCoreExcess (localRho E (U k))
          ((HigherDimLFPP.DGZ.cbox c (outerRatio * radius k) \
        HigherDimLFPP.DGZ.obox c (radius k)) ∩ K)
          (HigherDimLFPP.DGZ.cbox c (radius k))
          (HigherDimLFPP.DGZ.obox c (outerRatio * radius k)) (ε / C) (u k)).toReal + δ k) /
          (C - α + ε)) ≤ AH * s r z) :
    S21SiteSlackEnvelope E K s C α ε outerRatio AH Lmax ρtop z r := by
  refine ⟨c, radius, U, fun k => u k * (localCoreExcess (localRho E (U k))
      ((HigherDimLFPP.DGZ.cbox c (outerRatio * radius k) \
        HigherDimLFPP.DGZ.obox c (radius k)) ∩ K)
      (HigherDimLFPP.DGZ.cbox c (radius k))
      (HigherDimLFPP.DGZ.obox c (outerRatio * radius k)) (ε / C) (u k)).toReal + δ k, N,
    hrad, hnest, hcube, htop, hUK, fun k => ?_, fun k hk => ?_, henv⟩
  · exact add_nonneg (mul_nonneg (hu k).le ENNReal.toReal_nonneg) (hδ k).le
  · exact s21_slackArm_of_localCoreExcess E hval (harm k) (hu k) (hδ k) (hfin k hk)

end PositiveQMetric

#print axioms PositiveQMetric.s21_le_visitSpan
#print axioms PositiveQMetric.s21_spanGood_of_slackEnvelope
#print axioms PositiveQMetric.s21_competitor_envelope_of_canonical
#print axioms PositiveQMetric.s21_siteSlackEnvelope_of_cores
