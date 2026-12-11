import PositiveQMetric.S20.S20ChainSpanCap
import PositiveQMetric.S20.S20ChainSample
import PositiveQMetric.S19.B2_Restoration
import PositiveQMetric.S21.LabelShellClose
import PositiveQMetric.Interfaces.I15Inputs
import PositiveQMetric.S20.S20Chain

/-!
# S20-SpanCapR: §20's corrected span cap (Lemma 13.37 (2) for paths starting and ending outside `W`)

Target: `ThinShellSpanCapInputR` (`S20/S20ChainSpanCap.lean`) instantiated exactly as
`s20_prop1342_atLabels` / `_template` (`S20/S20Chain.lean`) consume it, for field 3's pair
(canonical strong `Ecan`, strong `Dcomp`, the pinned law `normLGFLaw p.d`), with the collector
`s20chColl = {|x|_∞ ≤ 3}`, the working region `s20W = {|x|_∞ < 4}`, and
`shells = ends = s20scrShells = {16/5 ≤ |x|_∞ < 15/4}` (inside both consumer windows).

* `s20scr_spanCap_det` (one outcome, deterministic): from Lemma 13.36's connector conclusion
  (13.33) (`S19.B2ShellConnectors`, unit `1`) for nested cubical shells `R_j ↑` inside
  `[16/5, 15/4)`, every continuous path on `[0,1]` with **both endpoints outside `W`** and every
  finite atomless chronological measure dominating `D`-length on the shell region satisfies the
  span cap with `H = Σ_j q^j H_j`, `q = ε/(c+ε)`, under the no-shortcut premise. This is the paper's
  proof of Lemma 13.37 (2): the collector intervals `I_j` of the nested shells and their untouched
  arms (`s19_exists_nested_collector_shells`, any atomless measure), the arms' metric continuity
  from the domination (`s20scr_isCurve_of_dom`), the connectors between selected contacts, the
  no-shortcut premise at the contact interval (its endpoints lie in `ends`, it contains a collector
  visit, and the connector stays in the open shell `⊆ W`), and the scalar iteration
  `s19_collector_span_of_no_shortcut`.
* `thinShellSpanCapInputR_holds` (probabilistic): for a canonical strong `Ecan`, a strong `Dcomp`
  with the consumer's comparison input `S21UpperComparisonInput` and every `c > 0`, there is
  `ε > 0` with `ThinShellSpanCapInputR … (s20chColl) (s20W) s20scrShells s20scrShells c ε`.
  Lemma 13.36–13.37 (`s19_lemma13_37_of_shellMesh`) at the configuration `(0,1)` with the explicit
  family `t4spR (16/5)`, all of whose inputs are proved (`t4sc_inputsAt_holds`: U3, SV-13.2, SV-13.3).
* `s20scrShells_sub_shells`, `s20scrShells_sub_ends`: the consumer windows `hsh`, `hends`.
* `s20_prop1342_atLabels_template_spanCapR` (consumer check): `s20_prop1342_atLabels_template` with
  `hspan` discharged at `csh = cA`; its only remaining named input is
  `S20NormalizedLocalDetourTemplateInput p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-! ### The shell region and contact set -/

/-- The shell region and contact set of §20's span cap: `16/5 ≤ |x|_∞ < 15/4`. -/
def s20scrShells (d : ℕ) : Set (Space d) := {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4}

/-- The consumer's shell window `hsh`. -/
theorem s20scrShells_sub_shells (d : ℕ) :
    s20scrShells d ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4} :=
  fun _ hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩

/-- The consumer's contact window `hends`. -/
theorem s20scrShells_sub_ends (d : ℕ) :
    s20scrShells d ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4} :=
  fun _ hx => hx

section Det

variable {d : ℕ}

/-- The cubical distance from the origin is `s20Rad`. -/
theorem s20scr_linfDist_zero (x : Space d) : linfDist 0 x = s20Rad x := by
  simp [linfDist, s20Rad]

/-- **Metric continuity from chronological domination.** If `D.len P a' b' ≤ μ([a',b'])` on every
subinterval of `[a,b]` and `μ` has no atoms, `P` is a `D`-curve on `[a,b]`. -/
theorem s20scr_isCurve_of_dom (D : ExtMetric (Space d)) {P : ℝ → Space d} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b)
    (hdom : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → D.len P a' b' ≤ μ (Icc a' b')) :
    D.IsCurve P a b := by
  refine ⟨hab, fun t₀ ht₀ => ?_⟩
  rw [ContinuousWithinAt, EMetric.tendsto_nhds]
  intro ε hε
  have hlim := tendsto_measure_Icc μ t₀
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hε))
  filter_upwards [inter_mem_nhdsWithin (Icc a b) (Metric.ball_mem_nhds t₀ (half_pos hδ))]
    with t ht
  obtain ⟨htI, htball⟩ := ht
  have hdist : |t - t₀| < δ / 2 := by simpa [Real.dist_eq] using htball
  set lo := min t t₀
  set hi := max t t₀
  have hlo : a ≤ lo := le_min htI.1 ht₀.1
  have hhi : hi ≤ b := max_le htI.2 ht₀.2
  have hlohi : lo ≤ hi := min_le_max
  have hlen := hdom lo hi hlo hlohi hhi
  have hsub : Icc lo hi ⊆ Icc (t₀ - δ / 2) (t₀ + δ / 2) := by
    have habs := abs_lt.mp hdist
    apply Icc_subset_Icc
    · exact le_min (by linarith) (by linarith)
    · exact max_le (by linarith) (by linarith)
  have hμ : μ (Icc lo hi) < ε := by
    refine (measure_mono hsub).trans_lt ?_
    exact hsmall (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hedist : edist ((D.pt ∘ P) t) ((D.pt ∘ P) t₀) ≤ D.len P lo hi := by
    change D (P t, P t₀) ≤ _
    rcases le_total t t₀ with h | h
    · simp only [lo, hi, min_eq_left h, max_eq_right h]
      exact D.le_len P h
    · simp only [lo, hi, min_eq_right h, max_eq_left h]
      rw [D.comm]
      exact D.le_len P h
  exact hedist.trans_lt (hlen.trans_lt hμ)

/-- **Lemma 13.37 (2) at one outcome, for paths starting and ending outside `W`.** Let `R_j ↑` be
cubical shell radii about `0` inside `[16/5, 15/4)` (so the closed shells lie in the shell region
`s20scrShells`), and assume Lemma 13.36's connector conclusion (13.33) with unit `1` and costs `H_j`.
For every continuous path `P` on `[0,1]` with `P 0, P 1 ∉ W`, every finite atomless measure `μ`
dominating `D`-length on the shell region, and every threshold `0 < b ≤ 1`: if no interval with
contact endpoints, a collector visit, mass `≥ b` and an internal `E`-shortcut in `W` of ratio `< c`
exists, the mass between two collector visits is at most `1/(1−q) + (Σ q^j H_j)/(c+ε)`. -/
theorem s20scr_spanCap_det {D E : ExtMetric (Space d)} {R : ℕ → ℝ} (hR : StrictMono R)
    (hR0 : 16 / 5 ≤ R 0) {Rb : ℝ} (hRb : ∀ j, R j ≤ Rb) (hRb' : Rb < 15 / 4)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {H : ℕ → ℝ≥0∞}
    (hconn : S19.B2ShellConnectors D E 0 R ε 1 H)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc (0 : ℝ) 1))
    (hP0 : P 0 ∉ s20W d) (hP1 : P 1 ∉ s20W d) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hdom : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) (s20scrShells d) →
      D.len P a b ≤ μ (Icc a b))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hno : ¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ s20scrShells d ∧ P t ∈ s20scrShells d ∧
        (∃ u ∈ Icc a t, P u ∈ s20chColl d) ∧
        ∃ ha : P a ∈ s20W d, ∃ ht : P t ∈ s20W d,
        ENNReal.ofReal b ≤ μ (Icc a t) ∧
        E.internal (s20W d) (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal c * μ (Icc a t))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1)
    (hP₁ : P t₁ ∈ s20chColl d) (hP₂ : P t₂ ∈ s20chColl d) :
    μ (Icc t₁ t₂) ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε))) +
      (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j) / ENNReal.ofReal (c + ε) := by
  classical
  have hd : 0 < c + ε := by linarith
  have hq : 0 < ε / (c + ε) := div_pos hε hd
  -- an infinite discounted series makes the bound trivial
  by_cases hsum : ∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j = ∞
  · rw [hsum, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top]
    exact le_top
  replace hsum := lt_top_iff_ne_top.mpr hsum
  -- the radial function and the nested collector intervals of the shells
  set f : ℝ → ℝ := fun t => linfDist 0 (P t) with hfdef
  have hf : ∀ t, f t = s20Rad (P t) := fun t => s20scr_linfDist_zero (P t)
  have hfc : ContinuousOn f (Icc 0 1) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist 0).comp_continuousOn hP
  have hRinf : ∀ j, R j < 15 / 4 := fun j => (hRb j).trans_lt hRb'
  have h0 : (15 / 4 : ℝ) < f 0 := by
    rw [hf]; have : ¬ s20Rad (P 0) < 4 := hP0; linarith [not_lt.mp this]
  have hT : (15 / 4 : ℝ) < f 1 := by
    rw [hf]; have : ¬ s20Rad (P 1) < 4 := hP1; linarith [not_lt.mp this]
  have hcol₁ : f t₁ ≤ 3 := by rw [hf]; exact hP₁
  have hcol₂ : f t₂ ≤ 3 := by rw [hf]; exact hP₂
  have hR3 : ∀ j, (3 : ℝ) < R j := fun j =>
    lt_of_lt_of_le (by norm_num) (hR0.trans (hR.monotone (Nat.zero_le j)))
  have ht₁I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁, ht₁₂.trans ht₂⟩
  have ht₂I : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.trans ht₁₂, ht₂⟩
  obtain ⟨a, b', u, v, hmain, -, hmass, hmassT, hbr⟩ :=
    s19_exists_nested_collector_shells μ R zero_le_one hfc hR hRinf h0 hT
      ⟨t₁, ht₁I, hcol₁.trans (hR3 0).le⟩
  have hRle : ∀ j, R j ≤ R (j + 1) := fun j => (hR (Nat.lt_succ_self j)).le
  have hRj0 : ∀ j, R 0 ≤ R j := fun j => hR.monotone (Nat.zero_le j)
  -- the two untouched arms lie in the closed shell, hence in the shell region
  have hclm : ∀ j, ∀ t ∈ Icc (u j) (a j), R j ≤ f t ∧ f t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, hfa, -, hfu, -, hin, -, -⟩ := hmain j
    exact S19.b2_Icc_bounds ⟨by rw [hfu]; exact hRle j, by rw [hfu]⟩
      ⟨by rw [hfa], by rw [hfa]; exact hRle j⟩ hin
  have hclp : ∀ j, ∀ t ∈ Icc (b' j) (v j), R j ≤ f t ∧ f t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, -, hfb, -, hfv, -, hout, -⟩ := hmain j
    exact S19.b2_Icc_bounds ⟨by rw [hfb], by rw [hfb]; exact hRle j⟩
      ⟨by rw [hfv]; exact hRle j, by rw [hfv]⟩ hout
  have hinsh : ∀ j t, R j ≤ f t → f t ≤ R (j + 1) → P t ∈ s20scrShells d := by
    intro j t h1 h2
    rw [hf] at h1 h2
    exact ⟨hR0.trans ((hRj0 j).trans h1), h2.trans_lt (hRinf (j + 1))⟩
  have hu0 : ∀ j, 0 ≤ u j := fun j => (hmain j).1
  have haT : ∀ j, a j ≤ 1 := fun j =>
    (hmain j).2.2.1.trans ((hmain j).2.2.2.1.le.trans (hmain j).2.2.2.2.1)
  have hb0 : ∀ j, 0 ≤ b' j := fun j =>
    ((hmain j).1.trans (hmain j).2.1.le).trans (hmain j).2.2.1
  have hvT : ∀ j, v j ≤ 1 := fun j => (hmain j).2.2.2.2.1
  have hdomm : ∀ j a₁ b₁, u j ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ a j → D.len P a₁ b₁ ≤ μ (Icc a₁ b₁) :=
    fun j a₁ b₁ h1 h2 h3 => hdom a₁ b₁ ((hu0 j).trans h1) h2 (h3.trans (haT j)) fun t ht =>
      hinsh j t (hclm j t ⟨h1.trans ht.1, ht.2.trans h3⟩).1
        (hclm j t ⟨h1.trans ht.1, ht.2.trans h3⟩).2
  have hdomp : ∀ j a₁ b₁, b' j ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ v j → D.len P a₁ b₁ ≤ μ (Icc a₁ b₁) :=
    fun j a₁ b₁ h1 h2 h3 => hdom a₁ b₁ ((hb0 j).trans h1) h2 (h3.trans (hvT j)) fun t ht =>
      hinsh j t (hclp j t ⟨h1.trans ht.1, ht.2.trans h3⟩).1
        (hclp j t ⟨h1.trans ht.1, ht.2.trans h3⟩).2
  have hlm : ∀ j, D.len P (u j) (a j) ≤ μ (Icc (u j) (a j)) := fun j =>
    hdomm j _ _ le_rfl (hmain j).2.1.le le_rfl
  have hlp : ∀ j, D.len P (b' j) (v j) ≤ μ (Icc (b' j) (v j)) := fun j =>
    hdomp j _ _ le_rfl (hmain j).2.2.2.1.le le_rfl
  have hcm : ∀ j, D.IsCurve P (u j) (a j) := fun j =>
    s20scr_isCurve_of_dom D (hmain j).2.1.le fun a₁ b₁ h1 h2 h3 => hdomm j a₁ b₁ h1 h2 h3
  have hcp : ∀ j, D.IsCurve P (b' j) (v j) := fun j =>
    s20scr_isCurve_of_dom D (hmain j).2.2.2.1.le fun a₁ b₁ h1 h2 h3 => hdomp j a₁ b₁ h1 h2 h3
  have harmm : ∀ j, S19.b2ShellArm 0 R j P (u j) (a j) := by
    intro j
    obtain ⟨-, hua, -, -, -, hfa, -, hfu, -, -, -, -⟩ := hmain j
    exact ⟨hua, hP.mono (Icc_subset_Icc (hu0 j) (haT j)), hclm j, Or.inl ⟨hfu, hfa⟩⟩
  have harmp : ∀ j, S19.b2ShellArm 0 R j P (b' j) (v j) := by
    intro j
    obtain ⟨-, -, -, hbv, -, -, hfb, -, hfv, -, -, -⟩ := hmain j
    exact ⟨hbv, hP.mono (Icc_subset_Icc (hb0 j) (hvT j)), hclp j, Or.inr ⟨hfb, hfv⟩⟩
  have hfinm : ∀ j, D.len P (u j) (a j) < ∞ := fun j => (hlm j).trans_lt (measure_lt_top _ _)
  have hfinp : ∀ j, D.len P (b' j) (v j) < ∞ := fun j => (hlp j).trans_lt (measure_lt_top _ _)
  -- Lemma 13.36's connectors between selected contacts
  choose tm htm tp htp γ c₀ c₁ hγ hγ0 hγ1 hγS hγlen using fun j =>
    hconn j P P (u j) (a j) (b' j) (v j) (harmm j) (harmp j) (hcm j) (hcp j) (hfinm j) (hfinp j)
  set arm : ℕ → ℝ≥0∞ := fun j => D.len P (u j) (a j) + D.len P (b' j) (v j) with harmdef
  have harm : ∀ j, arm j + μ (Icc (a j) (b' j)) ≤ μ (Icc (a (j + 1)) (b' (j + 1))) := fun j =>
    (add_le_add (add_le_add (hlm j) (hlp j)) le_rfl).trans (hmass j)
  have hq' : 0 < ε / (c + ε) := hq
  have hHfin := S19.b2_term_lt_top hq' hsum
  obtain ⟨hHsum, hHeq⟩ := S19.b2_tsum_toReal hq' hsum
  obtain ⟨hTnn, hTL, hTJ, hTarm, hcfin, hcost⟩ :=
    S19.b2_real_recurrence (μ := μ) (T := 1) (a := a) (b := b') (tm := tm) (tp := tp)
      (arm := arm) (Hj := H) (cost := fun j => E.len (γ j) (c₀ j) (c₁ j)) hε.le
      ENNReal.one_lt_top hHfin (fun j => (hbr j (tm j) (tp j) (htm j) (htp j)).1) hmassT harm
      (fun j => hγlen j)
  -- the no-shortcut premise at each contact interval
  have hnoj : ∀ j, b * (1 : ℝ≥0∞).toReal ≤ (μ (Icc (tm j) (tp j))).toReal →
      c * (μ (Icc (tm j) (tp j))).toReal ≤ (E.len (γ j) (c₀ j) (c₁ j)).toReal := by
    intro j hbig
    rw [ENNReal.toReal_one, mul_one] at hbig
    by_contra hlt
    push Not at hlt
    apply hno
    have ht₁J := (hmain j).2.2.2.2.2.2.2.2.2.2.2 t₁ ht₁I (hcol₁.trans (hR3 j).le)
    have hat₁ : a j < t₁ := lt_of_le_of_ne ht₁J.1 (by
      rintro rfl; rw [(hmain j).2.2.2.2.2.1] at hcol₁; linarith [hR3 j])
    have htmS : P (tm j) ∈ s20scrShells d := hinsh j _ (hclm j _ (htm j)).1 (hclm j _ (htm j)).2
    have htpS : P (tp j) ∈ s20scrShells d := hinsh j _ (hclp j _ (htp j)).1 (hclp j _ (htp j)).2
    have hW : ∀ x ∈ s20scrShells d, x ∈ s20W d := fun x hx =>
      show s20Rad x < 4 from hx.2.trans (by norm_num)
    have hγW : MapsTo (γ j) (Icc (c₀ j) (c₁ j)) (s20W d) := fun t ht => by
      have hx := hγS j ht
      show s20Rad (γ j t) < 4
      rw [← s20scr_linfDist_zero]
      exact hx.2.trans ((hRinf (j + 1)).trans (by norm_num))
    refine ⟨tm j, tp j, (hu0 j).trans (htm j).1,
      ((htm j).2.trans_lt hat₁).trans_le (ht₁J.2.trans (htp j).1), (htp j).2.trans (hvT j),
      htmS, htpS, ⟨t₁, ⟨(htm j).2.trans ht₁J.1, ht₁J.2.trans (htp j).1⟩, hP₁⟩,
      hW _ htmS, hW _ htpS, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Icc (tm j) (tp j)))]
      exact ENNReal.ofReal_le_ofReal hbig
    · have hint := E.internal_le_len (s20W d) (hγ j) hγW
      have heq : ((⟨P (tm j), hW _ htmS⟩, ⟨P (tp j), hW _ htpS⟩) : s20W d × s20W d) =
          (⟨γ j (c₀ j), hγW (left_mem_Icc.mpr (hγ j).1)⟩,
            ⟨γ j (c₁ j), hγW (right_mem_Icc.mpr (hγ j).1)⟩) := by
        ext <;> simp [hγ0 j, hγ1 j]
      rw [heq]
      refine hint.trans_lt ?_
      have hpos : 0 < c * (μ (Icc (tm j) (tp j))).toReal :=
        mul_pos hc (lt_of_lt_of_le hb hbig)
      calc E.len (γ j) (c₀ j) (c₁ j)
          = ENNReal.ofReal (E.len (γ j) (c₀ j) (c₁ j)).toReal :=
            (ENNReal.ofReal_toReal (hcfin j).ne).symm
        _ < ENNReal.ofReal (c * (μ (Icc (tm j) (tp j))).toReal) :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
        _ = ENNReal.ofReal c * μ (Icc (tm j) (tp j)) := by
            rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcap := s19_collector_span_of_no_shortcut hc hε ENNReal.toReal_nonneg hb hb1
    (fun j => (μ (Icc (a j) (b' j))).toReal) (fun j => (μ (Icc (tm j) (tp j))).toReal)
    (fun j => (arm j).toReal) (fun j => (E.len (γ j) (c₀ j) (c₁ j)).toReal)
    (fun j => (H j).toReal) hTnn hTL (fun j => ENNReal.toReal_nonneg) hTJ hTarm hcost hnoj
    hHsum
  rw [hHeq, ENNReal.toReal_one, mul_one] at hcap
  -- both collector visits lie in the first collector interval
  have hcol0 := (hmain 0).2.2.2.2.2.2.2.2.2.2.2
  have hsub : Icc t₁ t₂ ⊆ Icc (a 0) (b' 0) :=
    Icc_subset_Icc (hcol0 t₁ ht₁I (hcol₁.trans (hR3 0).le)).1
      (hcol0 t₂ ht₂I (hcol₂.trans (hR3 0).le)).2
  have h1q : 0 < 1 / (1 - ε / (c + ε)) :=
    one_div_pos.mpr (sub_pos.mpr ((div_lt_one hd).mpr (by linarith)))
  calc μ (Icc t₁ t₂) ≤ μ (Icc (a 0) (b' 0)) := measure_mono hsub
    _ = ENNReal.ofReal (μ (Icc (a 0) (b' 0))).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε)) +
          (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j).toReal / (c + ε)) :=
        ENNReal.ofReal_le_ofReal hcap
    _ = _ := by
        rw [ENNReal.ofReal_add h1q.le (div_nonneg ENNReal.toReal_nonneg hd.le),
          ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_toReal hsum.ne]

/-- **From the almost sure connectors to `ThinShellSpanCapInputR`.** If the discounted series
`Σ q^j H_j` of Lemma 13.36's shell costs is a.e.-measurable and, almost surely, finite with the
connectors (13.33) in unit `1` for nested shells `R_j ↑` inside `[16/5, 15/4)`, then the corrected
span cap holds with `H = Σ q^j H_j` on the good event and `H = ∞` off it. -/
theorem s20scr_input_of_ae {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {R : ℕ → ℝ} (hR : StrictMono R) (hR0 : 16 / 5 ≤ R 0)
    {Rb : ℝ} (hRb : ∀ j, R j ≤ Rb) (hRb' : Rb < 15 / 4) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (Hj : ℕ → Ω → ℝ≥0∞) (hHm : AEMeasurable (S19.b2Discounted (ε / (c + ε)) Hj) ℙ)
    (hae : ∀ᵐ ω ∂ℙ, S19.b2Discounted (ε / (c + ε)) Hj ω < ⊤ ∧
      S19.B2ShellConnectors (D ω) (E ω) 0 R ε (ENNReal.ofReal 1) (fun j => Hj j ω)) :
    ThinShellSpanCapInputR ℙ E D (s20chColl d) (s20W d) (s20scrShells d) (s20scrShells d) c ε := by
  classical
  let G : Set Ω := {ω | S19.B2ShellConnectors (D ω) (E ω) 0 R ε (ENNReal.ofReal 1) (fun j => Hj j ω)}
  let H' : Ω → ℝ≥0∞ := fun ω => if ω ∈ G then S19.b2Discounted (ε / (c + ε)) Hj ω else ⊤
  have hHeq : S19.b2Discounted (ε / (c + ε)) Hj =ᵐ[ℙ] H' := by
    filter_upwards [hae] with ω hω
    have hωG : ω ∈ G := hω.2
    simp only [H', hωG, ↓reduceIte]
  refine ⟨H', hHm.congr hHeq, ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    have hωG : ω ∈ G := hω.2
    simp only [H', hωG, ↓reduceIte]
    exact hω.1
  · intro ω P μ hP hP0 hP1 hfin hnull hdom b hb hno s t hs hst ht hPs hPt
    by_cases hω : ω ∈ G
    · have hconn : S19.B2ShellConnectors (D ω) (E ω) 0 R ε 1 (fun j => Hj j ω) := by
        have h : S19.B2ShellConnectors (D ω) (E ω) 0 R ε (ENNReal.ofReal 1)
            (fun j => Hj j ω) := hω
        rwa [ENNReal.ofReal_one] at h
      have h := s20scr_spanCap_det hR hR0 hRb hRb' hc hε hconn hP hP0 hP1 hdom hb.1 hb.2 hno
        hs hst ht hPs hPt
      simp only [H', hω, ↓reduceIte]
      exact h
    · simp only [H', hω, ↓reduceIte]
      rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top]
      exact le_top

end Det

/-! ### The corrected span cap for field 3's pair -/

/-- **S20-SpanCapR: Lemma 13.37 (2) for paths starting and ending outside `W`, for field 3's
pair.** For a canonical strong rule `Ecan`, a strong competitor `Dcomp` with the consumer's almost
sure upper comparison (`S21UpperComparisonInput`, as in `s20_prop1342_atLabels`), and every
thin-shell ratio `c > 0`, there is an arm charge `ε > 0` (Lemma 13.37's, `q = ε/(c+ε)`) such that
`ThinShellSpanCapInputR` holds for the pinned law with the collector `s20chColl`, the working region
`s20W`, and `shells = ends = s20scrShells = {16/5 ≤ |x|_∞ < 15/4}` (inside the consumer windows:
`s20scrShells_sub_shells`, `s20scrShells_sub_ends`). Route: Lemmas 13.36–13.37 at `(0, 1)` for the
explicit shell family `t4spR (16/5)` (`s19_lemma13_37_of_shellMesh`, inputs `t4sc_inputsAt_holds`),
the unit `fieldUnit … 1 0 = 1` a.s. (normalized field), and `s20scr_input_of_ae`. -/
theorem thinShellSpanCapInputR_holds (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric))
    {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ThinShellSpanCapInputR (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20scrShells p.d)
      (s20scrShells p.d) c ε := by
  obtain ⟨C, hC, hEC⟩ := hcmp
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h0 : (0 : ℝ) ≤ 16 / 5 := by norm_num
  have h1 : (16 / 5 : ℝ) < 15 / 4 := by norm_num
  obtain ⟨⟨L, _, _, _, _, loc, Rl, hU3⟩, Y, hcore, hpt⟩ :=
    t4sc_inputsAt_holds p Ecan hcan hE (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
      (t4spR_mono h1) (t4spR_gap _) (t4spN_spec h1)
  obtain ⟨pm, B, ε, hp, hp1, hB, hε, hsmall, -, -, hHm, -, hae⟩ :=
    s19_lemma13_37_of_shellMesh (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
      (t4spR_mono h1) (t4spR_le h1) (t4spR_gap _) (t4spN_spec h1) p.dimension (normLGFLaw p.d)
      hnorm.1 (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) ⟨hC, hEC⟩ loc Rl
      hU3 p.ξ.2 hE.1 0 one_pos Y hcore hpt hc
  have hsm : StrictMono (t4spR (16 / 5)) := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have h1' := t4spR_gap (16 / 5 : ℝ) j
    have h2 : 0 < t4spA (16 / 5 : ℝ) * (1 / 2 : ℝ) ^ j := mul_pos (t4spA_pos h1) (by positivity)
    linarith
  have hr1 : (fun j => (1 : ℝ) * t4spR (16 / 5) j) = t4spR (16 / 5) := funext fun j => one_mul _
  refine ⟨ε, hε, s20scr_input_of_ae hsm (t4spR_gt h1 0).le (t4spR_le h1) (t4spRb_lt h1) hc hε _
    hHm ?_⟩
  filter_upwards [hae, hnorm.2] with g hg hg0
  refine ⟨hg.1, ?_⟩
  have hunit : S19.fieldUnit p.ξ.1 (Q p) (id g) 1 0 = ENNReal.ofReal 1 := by
    have hg0' : sphereAvg g 1 0 = 0 := hg0
    simp only [S19.fieldUnit, id, hg0', mul_zero, Real.exp_zero, Real.one_rpow, mul_one]
  have h2 := hg.2.1
  rw [hunit, hr1] at h2
  exact h2

/-- `thinShellSpanCapInputR_holds` with the comparison taken from field 3's premise, the optimal
constant `I15OptimalConstant p Ecan Dcomp C` (as in `s20_prop1342_atLabels_of_optimal`). -/
theorem thinShellSpanCapInputR_holds_of_optimal (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ}
    (hC : Interfaces.I15OptimalConstant p Ecan Dcomp C) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ThinShellSpanCapInputR (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20scrShells p.d)
      (s20scrShells p.d) c ε :=
  thinShellSpanCapInputR_holds p hcan hE ⟨C, hC.1, hC.2.1⟩ hc

/-! ### Consumer check: §20's Proposition 13.42 at labels with the span cap discharged -/

/-- **Proposition 13.42 at labels for field 3's pair, with the corrected span cap discharged**
(`s20_prop1342_atLabels_template` with `hspan` from `thinShellSpanCapInputR_holds_of_optimal` at
`csh = cA`, `shells = ends = s20scrShells`). The only remaining named input is
`S20NormalizedLocalDetourTemplateInput p` (Lemma 13.39 in local form). -/
theorem s20_prop1342_atLabels_template_spanCapR (p : Parameters)
    (hN : S20NormalizedLocalDetourTemplateInput p) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hNorm : Normalized Ecan)
    (hD : Strong p Dcomp) {C : ℝ} (hC : Interfaces.I15OptimalConstant p Ecan Dcomp C) (τ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ))
    {c₀ : ℝ} (hτc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hc₀ : c₀ < cA) (hcc : cA < c₁)
    {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff hr z).toEquiv.symm ∘ P'))
                (s21Unit p r z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
                (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
                (s21Unit p r z g * b) (s21Unit p r z g * ε) := by
  obtain ⟨εsh, hεsh, hspan⟩ := thinShellSpanCapInputR_holds_of_optimal p hcan hE hC hcA
  exact s20_prop1342_atLabels_template p hN hcan hE hNorm hD hC τ hτ hτc₀
    (s20scrShells_sub_shells p.d) (s20scrShells_sub_ends p.d) hcA hεsh hspan hcA le_rfl hc₀ hcc
    hpr

end PositiveQMetric

#print axioms PositiveQMetric.s20scr_isCurve_of_dom
#print axioms PositiveQMetric.s20scr_spanCap_det
#print axioms PositiveQMetric.s20scr_input_of_ae
#print axioms PositiveQMetric.thinShellSpanCapInputR_holds
#print axioms PositiveQMetric.thinShellSpanCapInputR_holds_of_optimal
#print axioms PositiveQMetric.s20_prop1342_atLabels_template_spanCapR
