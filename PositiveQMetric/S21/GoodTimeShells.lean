import PositiveQMetric.S21.BadTimes
import PositiveQMetric.S15.Span
import PositiveQMetric.S17.Comparison

/-!
# SV-21.3: competitor visit spans contract at good times

The paragraph after Lemma 13.43, paper p. 94–95, text lines 4982–4991
(SV-21.3 of the blueprint), in its symmetric form (no additive core term).

The successful-annulus event used here is the **canonical** all-arm connector
event `AllArmAnnulus E hole outer buffer K (ε/C)` of Lemma 13.12 / SV-15.12:
it is a property of the canonical metric `E` alone, so it is one common
environment for every competitor path; nothing is conditioned on the random
competitor geodesic. The competitor enters only deterministically:

* its arms have `E`-length at most `C` times their `D`-time (`E ≤ C D`);
* at a good time `τ` (SV-21.2) the endpoint lower bound
  `E[K](P u, P v) ≥ (C-α)(v-u)` replaces geodesicity of `E`, on bracketing
  intervals `[u,v] ∋ τ` only.

`s21_goodTime_shell_contraction`: one successful annulus containing `P τ`
contracts the visit span by `q = ε/(C-α+ε) < 1`.
`s21_goodTime_nested_span_bound`: on nested annuli around `P τ`, the inner
visit span is at most `q^{#successes} L`; with `#successes ≥ κ log(1/ρ)` it is
at most `L ρ^β`, `β = -κ log q > 0` (`s21_goodTime_occupation_power`). The
density of successful annuli is the canonical environment output of
Lemma 13.12–13.14 / Lemma 2.9, an input from other sections.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S15

/-- **SV-21.3, single shell at a good time.** -/
theorem s21_goodTime_shell_contraction {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε r R τ : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (x : Space d) (hrR : r ≤ R) (hτin : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox x r)
    (buffer : Set (Space d))
    (hsuccess : AllArmAnnulus E (HigherDimLFPP.DGZ.cbox x r)
      (HigherDimLFPP.DGZ.obox x R) buffer K (ε / C))
    (hstart : (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x R)
    (hend : (P L : Space d) ∉ HigherDimLFPP.DGZ.obox x R) :
    visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox x r) ≤
      ε / (C - α + ε) * visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox x R) := by
  classical
  set Pc : ℝ → Space d := fun t => (P t : Space d) with hPc
  have hcg : 0 < C - α := sub_pos.mpr hα
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR
  have hin : (visitTimes Pc L (HigherDimLFPP.DGZ.cbox x r)).Nonempty := ⟨τ, hτ, hτin⟩
  have hout : (visitTimes Pc L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
    hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
  obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
  obtain ⟨s, t, hs, ht, hst, hspanIn, hlastIn⟩ := visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
  have hsτ : s ≤ τ := (hlastIn τ ⟨hτ, hτin⟩).1
  have hτt : τ ≤ t := (hlastIn τ ⟨hτ, hτin⟩).2
  have has : a ≤ s := (hlastOut s ⟨hs.1, hnest hs.2⟩).1
  have htb : t ≤ b := (hlastOut t ⟨ht.1, hnest ht.2⟩).2
  have hclosure : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
      (HigherDimLFPP.DGZ.isClosed_cbox x R)
  have havoid := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hambient
    (HigherDimLFPP.DGZ.isOpen_obox x R) ⟨ha.1.1, hab, hb.1.2⟩
    hstart hend (fun u hu hPu => hlastOut u ⟨hu, hclosure hPu⟩)
  have hPa : Pc a ∉ HigherDimLFPP.DGZ.obox x R := havoid.1 a ⟨ha.1.1, le_rfl⟩
  have hPb : Pc b ∉ HigherDimLFPP.DGZ.obox x R := havoid.2 b ⟨le_rfl, hb.1.2⟩
  -- the identity is `C`-Lipschitz from `D` to `E`, so `D`-curves are `E`-curves
  have hCE' : ∀ x y, E (x, y) ≤ ((C.toNNReal : ℝ≥0) : ℝ≥0∞) * D (x, y) := by
    intro x y; simpa [ENNReal.ofReal] using hCE x y
  have hLip := ExtMetric.lipschitz_identity_of_dist_le hCE'
  have hEcont : ContinuousOn (E.pt ∘ Pc) (Icc 0 L) :=
    hLip.continuous.comp_continuousOn hP.2
  let Q : ℝ → Space d := fun u => Pc (a + s - u)
  have hmaps : MapsTo (fun u => a + s - u) (Icc a s) (Icc 0 L) := by
    intro u hu
    constructor <;> linarith [ha.1.1, hs.1.2, hu.1, hu.2]
  have hsub₁ : Icc a s ⊆ Icc 0 L := Icc_subset_Icc ha.1.1 hs.1.2
  have hsub₂ : Icc t b ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 hb.1.2
  have hQE : E.IsCurve Q a s := ⟨has, hEcont.comp (by fun_prop) hmaps⟩
  have hQa : ContinuousOn Q (Icc a s) := hambient.comp (by fun_prop) hmaps
  have hlenD (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ L) :
      D.len Pc u w = ENNReal.ofReal (w - u) :=
    curveLength_of_hasUnitSpeedOn hunit ⟨hu, huw.trans hw⟩ ⟨hu.trans huw, hw⟩
  have hlenE (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ L) :
      E.len Pc u w ≤ ENNReal.ofReal (C * (w - u)) := by
    calc E.len Pc u w ≤ ENNReal.ofReal C * D.len Pc u w :=
          ExtMetric.len_le_mul_of_dist_le hCE Pc u w
      _ = ENNReal.ofReal (C * (w - u)) := by
          rw [hlenD u w hu huw hw, ENNReal.ofReal_mul hC.le]
  have hlenQ : E.len Q a s = E.len Pc a s := E.len_reverse Pc has
  have hEQ : E.len Q a s ≤ ENNReal.ofReal (C * (s - a)) := by
    rw [hlenQ]; exact hlenE a s ha.1.1 has hs.1.2
  have hEout : E.len Pc t b ≤ ENNReal.ofReal (C * (b - t)) := hlenE t b ht.1.1 htb hb.1.2
  have hQstart : Q a ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [Q] using hs.2
  have hQend : Q s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [Q] using hPa
  obtain ⟨u, hu, v, hv, γ, e, f, hγ, hγK, hγsource, hγtarget, hγlen⟩ :=
    hsuccess Q Pc a s t b hQE ⟨htb, hEcont.mono hsub₂⟩ hQa (hambient.mono hsub₂)
      (hEQ.trans_lt ENNReal.ofReal_lt_top) ((hEout).trans_lt ENNReal.ofReal_lt_top)
      (fun w hw => (P (a + s - w)).2) (fun w _ => (P w).2) hQstart hQend ht.2 hPb
  set u₀ := a + s - u with hu₀
  have hu₀a : a ≤ u₀ := by linarith [hu.2]
  have hu₀s : u₀ ≤ s := by linarith [hu.1]
  -- the connector is an `E`-curve inside `K` between `P u₀` and `P v`
  have hconn : E.internal K (P u₀, P v) ≤ E.len γ e f := by
    have h := E.internal_le_len K hγ (fun w hw => (hγK hw).2)
    have h1 : (⟨γ e, (hγK (left_mem_Icc.mpr hγ.1)).2⟩ : K) = P u₀ := Subtype.ext hγsource
    have h2 : (⟨γ f, (hγK (right_mem_Icc.mpr hγ.1)).2⟩ : K) = P v := Subtype.ext hγtarget
    rw [h1, h2] at h
    exact h
  have hupper : E.internal K (P u₀, P v) ≤ ENNReal.ofReal (ε * ((s - a) + (b - t))) := by
    calc E.internal K (P u₀, P v) ≤ E.len γ e f := hconn
      _ ≤ ENNReal.ofReal (ε / C) * (E.len Q a s + E.len Pc t b) := hγlen
      _ ≤ ENNReal.ofReal (ε / C) * (ENNReal.ofReal (C * (s - a)) +
            ENNReal.ofReal (C * (b - t))) := by gcongr
      _ = ENNReal.ofReal (ε * ((s - a) + (b - t))) := by
          rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
            ← ENNReal.ofReal_mul (div_nonneg hε hC.le)]
          congr 1
          field_simp
  have hlower := goodTime_endpoint_lower E K P
    (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) hτ hgood
    (ha.1.1.trans hu₀a) (hu₀s.trans hsτ) (hτt.trans hv.1) (hv.2.trans hb.1.2)
  have hreal : (E.internal K (P u₀, P v)).toReal ≤ ε * ((s - a) + (b - t)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    rwa [ENNReal.toReal_ofReal (by nlinarith)] at h
  have hkey : (C - α) * (t - s) ≤ ε * ((b - a) - (t - s)) := by
    have h1 : (C - α) * (t - s) ≤ (C - α) * (v - u₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hv.1]) hcg.le
    nlinarith
  rw [hspanIn, hspanOut, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **SV-21.3, nested shells at a good time.** On nested annuli around
`P τ` (radii `radius k`, outer ratio `outerRatio ≥ 1` with buffers between
successive shells), every successful canonical annulus contracts the
competitor visit span by `q = ε/(C-α+ε)`; unsuccessful ones use monotonicity.
Hence the innermost visit span is at most `q^{#successes} L`. -/
theorem s21_goodTime_nested_span_bound {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε outerRatio τ : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hratio : 1 ≤ outerRatio)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (x : Space d) (radius : ℕ → ℝ) (hradius : ∀ k, 0 ≤ radius k)
    (hnested : ∀ k, outerRatio * radius (k + 1) ≤ radius k)
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus E (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (outerRatio * radius k)) (buffer k) K (ε / C))
    (hendpoints : ∀ k, (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x (outerRatio * radius k) ∧
      (P L : Space d) ∉ HigherDimLFPP.DGZ.obox x (outerRatio * radius k))
    (n N : ℕ) (hτin : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox x (radius (n + N))) :
    visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox x (radius (n + N))) ≤
      (ε / (C - α + ε)) ^ ((Finset.range N).filter (fun k => good (n + k))).card * L := by
  set Pc : ℝ → Space d := fun t => (P t : Space d)
  have hq : 0 ≤ ε / (C - α + ε) := div_nonneg hε (by linarith)
  have hanti : ∀ k j, k ≤ j → radius j ≤ radius k := by
    intro k j hkj
    induction hkj with
    | refl => exact le_rfl
    | @step m _ ih =>
      have h1 : radius (m + 1) ≤ outerRatio * radius (m + 1) := by nlinarith [hradius (m + 1)]
      exact (h1.trans (hnested m)).trans ih
  have hinside (k : ℕ) : radius k ≤ outerRatio * radius k := by nlinarith [hradius k]
  let T : ℕ → ℝ := fun j => visitSpan Pc L
    (HigherDimLFPP.DGZ.cbox x (outerRatio * radius (n + j)))
  let goodN : ℕ → Bool := fun j => decide (j < N) && good (n + j)
  have hstep : ∀ j, T (j + 1) ≤ (if goodN j then ε / (C - α + ε) else 1) * T j := by
    intro j
    have hmon : T (j + 1) ≤ visitSpan Pc L (HigherDimLFPP.DGZ.cbox x (radius (n + j))) :=
      visitSpan_mono Pc L (HigherDimLQGMetric.DGZ.cbox_mono
        (by simpa [Nat.add_assoc] using hnested (n + j)))
    by_cases hg : goodN j = true
    · rw [ite_eq_left hg]
      simp only [goodN, Bool.and_eq_true, decide_eq_true_eq] at hg
      have hτj : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox x (radius (n + j)) :=
        HigherDimLQGMetric.DGZ.cbox_mono (hanti _ _ (by omega)) hτin
      exact hmon.trans (s21_goodTime_shell_contraction D E K P hC hα hε hCE hP hunit hambient
        hτ hgood x (hinside (n + j)) hτj (buffer (n + j)) (hsuccess (n + j) hg.2)
        (hendpoints (n + j)).1 (hendpoints (n + j)).2)
    · rw [ite_eq_right hg, one_mul]
      exact hmon.trans (visitSpan_mono Pc L (HigherDimLQGMetric.DGZ.cbox_mono (hinside (n + j))))
  have hbound := span_le_pow_successes hq T goodN (visitSpan_le Pc hP.1 _) hstep N
  have hcount : ((Finset.range N).filter (fun j => goodN j)).card =
      ((Finset.range N).filter (fun k => good (n + k))).card := by
    congr 1
    apply Finset.filter_congr
    intro j hj
    simp [goodN, Finset.mem_range.mp hj]
  rw [hcount] at hbound
  exact (visitSpan_mono Pc L (HigherDimLQGMetric.DGZ.cbox_mono (hinside (n + N)))).trans hbound

/-- **SV-21.3, occupation power law at a good time.** If at least `κ log(1/ρ)`
of the inspected nested annuli around `P τ` are successful (the canonical
environment density of Lemma 13.12 / Lemma 2.9), the competitor occupation of
the innermost box is at most `L ρ^β` with the deterministic exponent
`β = -κ log q > 0`, `q = ε/(C-α+ε)`, independent of the defect `Δ`. -/
theorem s21_goodTime_occupation_power {q κ L ρ span : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hρ : 0 < ρ) {count : ℕ}
    (hspan : span ≤ q ^ count * L) (hcount : κ * (-Real.log ρ) ≤ count) :
    0 < -(κ * Real.log q) ∧ span ≤ L * ρ ^ (-(κ * Real.log q)) := by
  obtain ⟨hβ, hpow⟩ := contraction_count_power hq0 hq1 hκ
  refine ⟨hβ, hspan.trans ?_⟩
  rw [mul_comm L]
  exact mul_le_mul_of_nonneg_right (hpow ρ count hρ hcount) hL

/-- The good-time contraction coefficient lies in `[0,1)` (`ε ≥ 0`, `α < C`). -/
theorem s21_goodTime_coefficient_lt_one {C α ε : ℝ} (hα : α < C) (hε : 0 ≤ ε) :
    0 ≤ ε / (C - α + ε) ∧ ε / (C - α + ε) < 1 := by
  have hden : 0 < C - α + ε := by linarith
  exact ⟨div_nonneg hε hden.le, (div_lt_one hden).mpr (by linarith)⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_goodTime_shell_contraction
#print axioms PositiveQMetric.s21_goodTime_nested_span_bound
#print axioms PositiveQMetric.s21_goodTime_occupation_power
#print axioms PositiveQMetric.s21_goodTime_coefficient_lt_one
