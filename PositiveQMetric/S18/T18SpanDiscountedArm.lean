import PositiveQMetric.S18.T18PDc3a
import PositiveQMetric.S14.CommonWeight
import PositiveQMetric.S15.BridgedShellDensity
import PositiveQMetric.S18.NormalizedExit

/-!
# L3-Span (1/2): untouched all-arm shells pass to the discounted metric

Helpers for `t18_discountedGeodesic_span` (`S18/T18SpanDiscounted.lean`; QAUDIT-9 §H2.5, lemma L3).

* `t18sd_real_crossing`, `t18sd_crossing_piece`: every arm from the closed cube `cbox x r` to the
  complement of the open cube `obox x R` contains a crossing piece `[a', b']` that starts in
  `cbox x r`, ends outside `obox x R` and stays in the closed annulus `r ≤ |· − x|_∞ ≤ R`.
* `t18sd_allArm_weighted`: if a weight `w ≥ 1` on that closed annulus and `w ≤ cw` on the
  connector buffer `V`, an all-arm annulus of `A` with buffer `V` and coefficient `C` is an all-arm
  annulus of the weighted metric `A^w` with buffer `V` and coefficient `cw · C`. The arms are cut
  down to their crossing pieces (where `A^w`-length `≥` `A`-length), the connector lives in `V`.
  With `w = 1` on the annulus and on `V` (an *untouched* shell) the coefficient is unchanged.
* `t18sdShellGood`: the **local** nested shell — the all-arm property of
  `cbox w (r₀ b^{-k}) ⊂ obox w (b r₀ b^{-k})` with connectors in `K` **and** in the buffer
  `r₀ b^{-k}/λ ≤ |· − w|_∞ ≤ λ b r₀ b^{-k}` (`λ ≥ 1`); it implies D3a's `t18pdc3aShellGood`
  (`t18sdShellGood_pdc3a`), whose buffer is `univ`.
* `t18sd_shellGood_weighted`: a local good shell of `A` on which the weight is `1` is a good shell
  (D3a's form) of `A^w`.
* `t18sd_internal_weighted_le`: `A^w[K] ≤ M · A[K]` when `w ≤ M`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-! ## Cubes and the crossing piece of an arm -/

/-- Membership in the open cube is the strict cubical radius bound. -/
theorem t18sd_mem_obox_iff {d : ℕ} {x z : Space d} {r : ℝ} (hr : 0 < r) :
    z ∈ HigherDimLFPP.DGZ.obox x r ↔ cubicalRadius (z - x) < r := by
  unfold cubicalRadius
  rw [pi_norm_lt_iff hr]
  simp only [HigherDimLFPP.DGZ.obox, PiLp.sub_apply, Real.norm_eq_abs]
  rfl

/-- **The last crossing of a band by a continuous real function.** If `φ a ≤ r < R ≤ φ b`, some
`[a', b'] ⊆ [a, b]` has `φ a' = r`, `φ b' = R` and `r ≤ φ ≤ R` on `[a', b']`. -/
theorem t18sd_real_crossing {φ : ℝ → ℝ} {a b r R : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hrR : r < R) (ha : φ a ≤ r) (hb : R ≤ φ b) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ φ a' = r ∧ φ b' = R ∧
      ∀ t ∈ Icc a' b', r ≤ φ t ∧ φ t ≤ R := by
  -- the first time at level `≥ R`
  set S : Set ℝ := Icc a b ∩ φ ⁻¹' Ici R with hS
  have hSc : IsClosed S := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨b, ⟨le_refl a |>.trans hab, le_rfl⟩, hb⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set b' := sInf S with hb'def
  have hb'S : b' ∈ S := hSc.csInf_mem hSne hSbdd
  have hbelow : ∀ t ∈ Icc a b, t < b' → φ t < R := by
    intro t ht htb
    by_contra hcon
    have := csInf_le hSbdd ⟨ht, (not_lt.mp hcon : R ≤ φ t)⟩
    linarith
  have hab' : a < b' := by
    rcases eq_or_lt_of_le hb'S.1.1 with h | h
    · exfalso
      have h2 : R ≤ φ b' := hb'S.2
      rw [← h] at h2
      linarith
    · exact h
  have hb'b : b' ≤ b := hb'S.1.2
  have hsub1 : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl hb'b
  have hφb' : φ b' = R := by
    refine le_antisymm ?_ hb'S.2
    by_contra hcon
    have hlt : R < φ b' := not_le.mp hcon
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hab'.le (hφ.mono hsub1)
      (⟨by linarith, hlt.le⟩ : R ∈ Icc (φ a) (φ b'))
    rcases eq_or_lt_of_le ht.2 with htb | htb
    · rw [htb] at hφt; linarith
    · have := hbelow t (hsub1 ht) htb; linarith
  -- the last time at level `≤ r` before `b'`
  set T : Set ℝ := Icc a b' ∩ φ ⁻¹' Iic r with hT
  have hTc : IsClosed T := (hφ.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨a, ⟨le_rfl, hab'.le⟩, ha⟩
  have hTbdd : BddAbove T := ⟨b', fun t ht => ht.1.2⟩
  set a' := sSup T with ha'def
  have ha'T : a' ∈ T := hTc.csSup_mem hTne hTbdd
  have habove : ∀ t ∈ Icc a b', a' < t → r < φ t := by
    intro t ht hat
    by_contra hcon
    have := le_csSup hTbdd ⟨ht, (not_lt.mp hcon : φ t ≤ r)⟩
    linarith
  have ha'b' : a' < b' := by
    rcases eq_or_lt_of_le ha'T.1.2 with h | h
    · exfalso
      have h2 : φ a' ≤ r := ha'T.2
      rw [h, hφb'] at h2
      linarith
    · exact h
  have hsub2 : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'T.1.1 hb'b
  have hφa' : φ a' = r := by
    refine le_antisymm ha'T.2 ?_
    by_contra hcon
    have hlt : φ a' < r := not_le.mp hcon
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc ha'b'.le (hφ.mono hsub2)
      (⟨hlt.le, by linarith⟩ : r ∈ Icc (φ a') (φ b'))
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · rw [← hta] at hφt; linarith
    · have := habove t ⟨ha'T.1.1.trans ht.1, ht.2⟩ hta; linarith
  refine ⟨a', b', ha'T.1.1, ha'b', hb'b, hφa', hφb', fun t ht => ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with hta | hta
    · rw [← hta, hφa']
    · exact (habove t ⟨ha'T.1.1.trans ht.1, ht.2⟩ hta).le
  · rcases eq_or_lt_of_le ht.2 with htb | htb
    · rw [htb, hφb']
    · exact (hbelow t (hsub2 ht) htb).le

/-- **The crossing piece of an arm.** A continuous path on `[a, b]` from `cbox x r` to the
complement of `obox x R` (`0 < r < R`) has a sub-piece `[a', b']` from `cbox x r` to the complement
of `obox x R` inside the closed annulus `r ≤ |· − x|_∞ ≤ R`. -/
theorem t18sd_crossing_piece {d : ℕ} {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hPc : ContinuousOn P (Icc a b)) {x : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (ha : P a ∈ HigherDimLFPP.DGZ.cbox x r) (hb : P b ∉ HigherDimLFPP.DGZ.obox x R) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ P a' ∈ HigherDimLFPP.DGZ.cbox x r ∧
      P b' ∉ HigherDimLFPP.DGZ.obox x R ∧
      ∀ t ∈ Icc a' b', r ≤ cubicalRadius (P t - x) ∧ cubicalRadius (P t - x) ≤ R := by
  have hφ : ContinuousOn (fun t => cubicalRadius (P t - x)) (Icc a b) :=
    continuous_cubicalRadius.comp_continuousOn (hPc.sub continuousOn_const)
  have ha' : cubicalRadius (P a - x) ≤ r := (t18pdc3a_mem_cbox_iff hr.le).mp ha
  have hb' : R ≤ cubicalRadius (P b - x) :=
    not_lt.mp fun h => hb ((t18sd_mem_obox_iff (hr.trans hrR)).mpr h)
  obtain ⟨a', b', h1, h2, h3, h4, h5, h6⟩ := t18sd_real_crossing hab hφ hrR ha' hb'
  refine ⟨a', b', h1, h2, h3, (t18pdc3a_mem_cbox_iff hr.le).mpr h4.le, ?_, h6⟩
  exact t18pdc3a_notMem_obox (hr.trans hrR) h5.ge

/-- Length is monotone under passing to a sub-interval. -/
theorem t18sd_len_mono {α : Type*} (D : ExtMetric α) (P : ℝ → α) {a a' b' b : ℝ}
    (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) : D.len P a' b' ≤ D.len P a b := by
  rw [← D.len_add P ha (hab.trans hb), ← D.len_add P hab hb]
  exact le_self_add.trans le_add_self

/-! ## The all-arm property under a weight that is `1` on the shell -/

/-- **All-arm annuli pass to a weighted metric.** If the weight is `≥ 1` on the closed annulus
`r ≤ |· − x|_∞ ≤ R` (where the crossing pieces of arms live) and `≤ cw` on the connector buffer
`V`, an all-arm annulus of `A` with coefficient `C` is one of `A^w` with coefficient `cw · C`. -/
theorem t18sd_allArm_weighted {d : ℕ} (A : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ A.val)) (hpos : ∀ v, 0 < w v) {x : Space d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {V K : Set (Space d)} {C cw : ℝ} (hcw : 0 ≤ cw)
    (hann : ∀ v, r ≤ cubicalRadius (v - x) → cubicalRadius (v - x) ≤ R → 1 ≤ w v)
    (hV : ∀ v ∈ V, w v ≤ cw)
    (h : S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R) V K C) :
    S15.AllArmAnnulus (A.weighted w hw hpos) (HigherDimLFPP.DGZ.cbox x r)
      (HigherDimLFPP.DGZ.obox x R) V K (cw * C) := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  obtain ⟨a', b', ha', hab', hb', hPa', hPb', hPann⟩ :=
    t18sd_crossing_piece hP.1 hPc hr hrR hPa hPb
  obtain ⟨c', e', hc', hce', he', hQa', hQb', hQann⟩ :=
    t18sd_crossing_piece hQ.1 hQc hr hrR hQa hQb
  have hsubP : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
  have hsubQ : Icc c' e' ⊆ Icc c e := Icc_subset_Icc hc' he'
  -- the pieces have finite weighted length, hence are finite `A`-curves
  have hP'f : (A.weighted w hw hpos).len P a' b' ≠ ⊤ :=
    ne_top_of_le_ne_top hPf.ne (t18sd_len_mono _ P ha' hab'.le hb')
  have hQ'f : (A.weighted w hw hpos).len Q c' e' ≠ ⊤ :=
    ne_top_of_le_ne_top hQf.ne (t18sd_len_mono _ Q hc' hce'.le he')
  obtain ⟨hP'cA, hP'fA⟩ := (A.rectifiable_weighted_iff w hw hpos hab'.le).mp
    ⟨hP.2.mono hsubP, hP'f⟩
  obtain ⟨hQ'cA, hQ'fA⟩ := (A.rectifiable_weighted_iff w hw hpos hce'.le).mp
    ⟨hQ.2.mono hsubQ, hQ'f⟩
  -- on the annulus the weighted length dominates the original length
  have hP'le : A.len P a' b' ≤ (A.weighted w hw hpos).len P a' b' := by
    rw [A.len_weighted w hw hpos hP'cA]
    have := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength (w := w ∘ A.val)
      (P := A.pt ∘ P) hab'.le (fun t ht => hann (P t) (hPann t ht).1 (hPann t ht).2)
    rwa [ENNReal.ofReal_one, one_mul] at this
  have hQ'le : A.len Q c' e' ≤ (A.weighted w hw hpos).len Q c' e' := by
    rw [A.len_weighted w hw hpos hQ'cA]
    have := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength (w := w ∘ A.val)
      (P := A.pt ∘ Q) hce'.le (fun t ht => hann (Q t) (hQann t ht).1 (hQann t ht).2)
    rwa [ENNReal.ofReal_one, one_mul] at this
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγVK, hγs, hγt, hγlen⟩ :=
    h P Q a' b' c' e' ⟨hab'.le, hP'cA⟩ ⟨hce'.le, hQ'cA⟩ (hPc.mono hsubP) (hQc.mono hsubQ)
      (lt_top_iff_ne_top.mpr hP'fA) (lt_top_iff_ne_top.mpr hQ'fA) (hPK.mono_left hsubP)
      (hQK.mono_left hsubQ) hPa' hPb' hQa' hQb'
  have hγf : A.len γ s t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hP'fA, hQ'fA⟩)) hγlen
  obtain ⟨hγcW, -⟩ := (A.rectifiable_weighted_iff w hw hpos hγ.1).mpr ⟨hγ.2, hγf⟩
  refine ⟨u, hsubP hu, v, hsubQ hv, γ, s, t, ⟨hγ.1, hγcW⟩, hγVK, hγs, hγt, ?_⟩
  calc (A.weighted w hw hpos).len γ s t ≤ ENNReal.ofReal cw * A.len γ s t := by
        rw [A.len_weighted w hw hpos hγ.2]
        exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
          (fun τ hτ => hV _ (hγVK hτ).1)
    _ ≤ ENNReal.ofReal cw * (ENNReal.ofReal C * (A.len P a' b' + A.len Q c' e')) :=
        mul_le_mul_right hγlen _
    _ ≤ ENNReal.ofReal cw * (ENNReal.ofReal C *
          ((A.weighted w hw hpos).len P a b + (A.weighted w hw hpos).len Q c e)) := by
        gcongr
        · exact hP'le.trans (t18sd_len_mono _ P ha' hab'.le hb')
        · exact hQ'le.trans (t18sd_len_mono _ Q hc' hce'.le he')
    _ = ENNReal.ofReal (cw * C) *
          ((A.weighted w hw hpos).len P a b + (A.weighted w hw hpos).len Q c e) := by
        rw [ENNReal.ofReal_mul hcw, mul_assoc]

/-! ## Local nested shells -/

open Classical in
/-- **Local success of the `k`-th nested all-arm shell** `cbox w (r₀ b^{-k}) ⊂ obox w (b r₀ b^{-k})`
about `w`: every pair of crossing arms in `K` has a connector in `K` **inside the buffer**
`r₀ b^{-k}/λ ≤ |· − w|_∞ ≤ λ b r₀ b^{-k}` of `A`-length at most `C` times the arms' lengths
(Lemma 12.9's working buffer; D3a's `t18pdc3aShellGood` is the same with buffer `univ`). -/
def t18sdShellGood {d : ℕ} (A : ExtMetric (Space d)) (K : Set (Space d)) (C b r₀ lam : ℝ)
    (w : Space d) (k : ℕ) : Bool :=
  decide (S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox w (r₀ / b ^ k))
    (HigherDimLFPP.DGZ.obox w (b * (r₀ / b ^ k)))
    {v | r₀ / b ^ k / lam ≤ cubicalRadius (v - w) ∧
      cubicalRadius (v - w) ≤ lam * (b * (r₀ / b ^ k))} K C)

open Classical in
/-- A local good shell is a good shell in D3a's sense (buffer `univ`). -/
theorem t18sdShellGood_pdc3a {d : ℕ} {A : ExtMetric (Space d)} {K : Set (Space d)}
    {C b r₀ lam : ℝ} {w : Space d} {k : ℕ} (h : t18sdShellGood A K C b r₀ lam w k = true) :
    t18pdc3aShellGood A K C b r₀ w k = true := by
  unfold t18sdShellGood at h
  unfold t18pdc3aShellGood
  exact decide_eq_true ((of_decide_eq_true h).mono subset_rfl subset_rfl (subset_univ _))

open Classical in
/-- **An untouched local good shell of `A` is a good shell of `A^w`** (D3a's form): if the weight
is `1` on the buffer `r₀ b^{-k}/λ ≤ |· − w|_∞ ≤ λ b r₀ b^{-k}` (`λ ≥ 1`), the coefficient is
unchanged. -/
theorem t18sd_shellGood_weighted {d : ℕ} (A : ExtMetric (Space d)) (wt : Space d → ℝ)
    (hw : Continuous (wt ∘ A.val)) (hpos : ∀ v, 0 < wt v) {K : Set (Space d)} {C b r₀ lam : ℝ}
    (hb : 1 < b) (hr₀ : 0 < r₀) (hlam : 1 ≤ lam) (z : Space d) (k : ℕ)
    (hw1 : ∀ v, r₀ / b ^ k / lam ≤ cubicalRadius (v - z) →
      cubicalRadius (v - z) ≤ lam * (b * (r₀ / b ^ k)) → wt v = 1)
    (hgood : t18sdShellGood A K C b r₀ lam z k = true) :
    t18pdc3aShellGood (A.weighted wt hw hpos) K C b r₀ z k = true := by
  have hbpos : 0 < b := by linarith
  have hrk : 0 < r₀ / b ^ k := div_pos hr₀ (pow_pos hbpos k)
  have hlt : r₀ / b ^ k < b * (r₀ / b ^ k) := by nlinarith
  have hin : r₀ / b ^ k / lam ≤ r₀ / b ^ k := div_le_self hrk.le hlam
  have hout : b * (r₀ / b ^ k) ≤ lam * (b * (r₀ / b ^ k)) := by
    have : 0 ≤ b * (r₀ / b ^ k) := by positivity
    nlinarith
  have hgood' := of_decide_eq_true (by unfold t18sdShellGood at hgood; exact hgood)
  have hW := t18sd_allArm_weighted A wt hw hpos hrk hlt (cw := 1) zero_le_one
    (fun v h1 h2 => (hw1 v (hin.trans h1) (h2.trans hout)).ge)
    (fun v hv => (hw1 v hv.1 hv.2).le) hgood'
  rw [one_mul] at hW
  unfold t18pdc3aShellGood
  exact decide_eq_true (hW.mono subset_rfl subset_rfl (subset_univ _))

/-! ## Internal distances under a bounded weight -/

/-- **A weight `≤ M` multiplies internal distances by at most `M`.** -/
theorem t18sd_internal_weighted_le {α : Type*} (A : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ A.val)) (hpos : ∀ v, 0 < w v) {M : ℝ} (hM : 0 < M)
    (hwM : ∀ v, w v ≤ M) (U : Set α) (p : U × U) :
    (A.weighted w hw hpos).internal U p ≤ ENNReal.ofReal M * A.internal U p := by
  set m : ℝ≥0∞ := ENNReal.ofReal M with hm
  have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  have hmt : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : m⁻¹ * (A.weighted w hw hpos).internal U p ≤ A.internal U p := by
    rw [A.internal_eq_iInf_len U p]
    refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
      le_iInf fun hU => le_iInf fun ha => le_iInf fun hb => ?_
    by_cases hfin : A.len P a b = ⊤
    · rw [hfin]; exact le_top
    obtain ⟨hcW, -⟩ := (A.rectifiable_weighted_iff w hw hpos hP.1).mpr ⟨hP.2, hfin⟩
    have h1 := (A.weighted w hw hpos).internal_le_len U ⟨hP.1, hcW⟩ hU
    have hpe : ((⟨P a, hU (left_mem_Icc.mpr hP.1)⟩, ⟨P b, hU (right_mem_Icc.mpr hP.1)⟩) :
        U × U) = p := Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [hpe] at h1
    have h2 : (A.weighted w hw hpos).len P a b ≤ m * A.len P a b := by
      rw [A.len_weighted w hw hpos hP.2]
      exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength (fun t _ => hwM (P t))
    calc m⁻¹ * (A.weighted w hw hpos).internal U p ≤ m⁻¹ * (m * A.len P a b) :=
          mul_le_mul_right (h1.trans h2) _
      _ = A.len P a b := by rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hmt, one_mul]
  calc (A.weighted w hw hpos).internal U p =
        m * (m⁻¹ * (A.weighted w hw hpos).internal U p) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
    _ ≤ m * A.internal U p := mul_le_mul_right key _

end PositiveQMetric
