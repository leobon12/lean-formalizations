import PositiveQMetric.S18.C7Rev3
import PositiveQMetric.S18.O13C7
import PositiveQMetric.S18.EscC7

/-!
# O16C7: the recount with the landed builder, and D3a's selection with the deep visit

* `T18F4RecountC7c` — `T18F4RecountC7b` (`C7Rev3.lean:637`) with the field `o13 : T18F4O13C7bV p` (the
  builder as proved, 5a6cd2820: `o13c7bV_holds`), every other field identical.
* `o16c7_labelGeometryEnvV` — `c7r2_labelGeometryEnv` (`C7Rev2.lean:214`) with the deep visit kept: the
  level-selection step already has a working site `z` with `|Q t − z|_∞ < 64^j/2` (= `r/128` at the label
  radius `r = 64^{j+1}`), which `T18PDc3aLabelAt` weakens to `< r/2`; the copy returns it, with
  `gOf j z = g`. Proof verbatim except the last `refine`.
* `o16c7_deepVisit_of_labels` — at `gOf = id` (the C7 labels `T18C4Lab`, site = centre) the selected
  label sets satisfy O13's premise (V) `T18O13DeepVisit` (`< r/4`).
* `T18F4RecountC7c.of_landed` — the recount from O1's construction input and EscC7 (everything else is a
  landed theorem).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-- **Field 4's recount at C7 with the builder as proved** (`T18F4RecountC7b` with `o13 : T18F4O13C7bV p`;
orchestrator addendum after 5a6cd2820). -/
structure T18F4RecountC7c (p : Parameters) : Prop where
  o0prof : T18F4ProfileBridgeC7 p
  o1 : T18F4O1C7 p
  o1x : T18F4CrossC7E p
  o3 : T18F4O3C7 p
  o4 : T18F4O4 p
  o5 : T18F4O5C7 p
  o6 : T18F4O6C7rL p
  o7a : T18F4UntouchedC7 p
  o9nu : T18F4O9NuC7 p
  o9pc : T18F4O9PCC7 p
  o11 : T18F4O11C7pc p
  o11e4 : T18F4O11C7E4pc p
  o12 : T18F4O12C7 p
  o12A : T18F4O12C7A p
  esc : T18F4EscC7 p
  /-- O13C7, corrected and proved (`o13c7bV_holds`, 5a6cd2820). -/
  o13 : T18F4O13C7bV p
  o14 : T18F4O14C7L p
  o15 : T18F4O15 p
  spanM : S18SpanClauseNullMeas p

/-- **The corrected recount from O1's construction input** (everything else is landed: EscC7 is
`escC7_holds`, 210df1f57; the builder is `o13c7bV_holds`, 5a6cd2820). -/
theorem T18F4RecountC7c.of_landed (p : Parameters) (h1 : O1CertSConstructInputAll p) :
    T18F4RecountC7c p :=
  ⟨c7r_profileBridge_holds p, o1c7_of_certS p (o1certs_holds_all p h1),
    c7r_crossE_of_bridge p (c7r_profileBridge_holds p), o3c7_holds p, t18F4_o4 p,
    o5c7_F4O5C7_holds p, o6c7r_holds p, c7c_untouched_holds p, o9nu_holds p, o9pc_holds p,
    t18F4_o11C7pc p, t18F4_o11C7E4pc p, t18F4_o12C7 p, @t18F4_o12C7A p, escC7_holds p,
    o13c7bV_holds p, @o14c7_holds p, o15ex_o15 p, o16_spanClauseNullMeas_holds p⟩

/-- `T18F4RecountC7b` gives `T18F4RecountC7c` once the builder is replaced by the proved one. -/
theorem T18F4RecountC7c.of_b {p : Parameters} (h : T18F4RecountC7b p) : T18F4RecountC7c p :=
  ⟨h.o0prof, h.o1, h.o1x, h.o3, h.o4, h.o5, h.o6, h.o7a, h.o9nu, h.o9pc, h.o11, h.o11e4, h.o12, h.o12A,
    h.esc, o13c7bV_holds p, h.o14, h.o15, h.spanM⟩

open Classical in
/-- **D3a with the chain environment and the deep visit** (`c7r2_labelGeometryEnv`, proof verbatim,
conclusion strengthened): every central time `t` carries a D3a label `(j, g)` with `Env g (j + 1)` and a
working site `z` with `|Q t − z|_∞ < 64^j/2` and `gOf j z = g`. -/
theorem o16c7_labelGeometryEnvV {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (G : Set ℤ) (Env : Space d → ℤ → Prop)
    {aH AH Lcap ρ ε R sR ℓ C b r₀ L : ℝ} {N₁ n₁ N₂ n₂ : ℕ}
    (hR : 0 < R) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hsR : 0 < sR)
    (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀) (hbr₀ : b * r₀ ≤ R / 16)
    (hρ98 : ρ ≤ 9 / 8) (hρsep : ρ * R ≤ r₀ / b ^ N₁)
    (hocc : (C / (1 + C)) ^ n₁ * Lcap < ℓ / 4)
    (hW32 : 32 ≤ (scaleWin ε R).ncard)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L))
    (hx : cubicalRadius (Q 0 : Space d) ≤ 5 * R / 4)
    (hy : 7 * R / 4 ≤ cubicalRadius (Q L : Space d))
    (hcap : L ≤ Lcap * sR)
    (hdens : T18PDbMarginalDenseAt G ε R) (hhalf : T18PDbWorkingHalfDensity Work G ε R)
    (hspan : CappedSpanEvent A s AH Lcap ρ R ε sR)
    (hchainPt : ∀ x ∈ cappedConstraint (0 : Space d) R,
      32 * {j ∈ scaleWin ε R | ¬ ∀ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 →
        Work z j → Env (gOf j z) (j + 1)}.ncard ≤ (scaleWin ε R).ncard)
    (hWork : T18PDc3aWorkCrossing A s Work gOf aH)
    (hmac : ∀ a c : Space d, cubicalRadius a = 11 * R / 8 → cubicalRadius c = 13 * R / 8 →
      ENNReal.ofReal (ℓ * sR) ≤ A (a, c))
    (hshell₁ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ w k).card)
    (hshell₂ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₂ ≤ ((Finset.range N₂).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ w k).card) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ L ∧ ℓ * sR ≤ v - u ∧
      (∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (Q τ : Space d) ∧
        cubicalRadius (Q τ : Space d) ≤ 13 * R / 8) ∧
      ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space d,
        T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N₂ n₂ (fun τ => (Q τ : Space d)) L u v t
          j g ∧ Env g (j + 1) ∧
        ∃ z : Space d, cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ gOf j z = g := by
  set P : ℝ → Space d := fun τ => (Q τ : Space d) with hPdef
  have hL0 : 0 ≤ L := hgeo.1.1
  have hcr : ∀ x : Space d, cubicalRadius (x - 0) = cubicalRadius x := fun x => by rw [sub_zero]
  have hrev : ∀ a c : Space d, cubicalRadius a - cubicalRadius c ≤ cubicalRadius (a - c) :=
    fun a c => by have := t18pdc3a_abs_sub_le a c; rwa [hcr, hcr] at this
  have hrev' : ∀ a c : Space d, cubicalRadius c - cubicalRadius a ≤ cubicalRadius (a - c) :=
    fun a c => by
      have := hrev c a
      have hs : cubicalRadius (c - a) = cubicalRadius (a - c) := by
        unfold cubicalRadius
        rw [show (fun i : Fin d => (c - a) i) = -(fun i : Fin d => (a - c) i) by
          funext i; simp, norm_neg]
      linarith
  -- the crossing portion `[u, v]`
  have hfc : ContinuousOn (fun τ => cubicalRadius (P τ)) (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn hcont
  obtain ⟨v, hvI, hv0, hvval, hvbelow⟩ := exists_first_ge hfc
    (show cubicalRadius (P 0) < 13 * R / 8 by simp only [P]; linarith)
    ⟨L, right_mem_Icc.mpr hL0, by simp only [P]; linarith⟩
  have hfc' : ContinuousOn (fun τ => cubicalRadius (P τ)) (Icc 0 v) :=
    hfc.mono (Icc_subset_Icc le_rfl hvI.2)
  obtain ⟨u, huI, huv, huval, huabove⟩ := exists_last_le hfc' hvI.1
    (show cubicalRadius (P 0) ≤ 11 * R / 8 by simp only [P]; linarith)
    (show 11 * R / 8 < cubicalRadius (P v) by rw [hvval]; linarith)
  have hband : ∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧
      cubicalRadius (P τ) ≤ 13 * R / 8 := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h, huval]
      · exact (huabove τ ⟨h, hτ.2⟩).le
    · rcases eq_or_lt_of_le hτ.2 with h | h
      · rw [h, hvval]
      · exact (hvbelow τ ⟨huI.1.trans hτ.1, h⟩).le
  -- length of the crossing portion
  have hlen : ℓ * sR ≤ v - u := by
    have h1 := hmac (P u) (P v) huval hvval
    have h2 := A.le_len P huv.le
    have h3 : A.len P u v = ENNReal.ofReal (v - u) :=
      S15.len_eq_of_hasUnitSpeedOn hunit huI.1 huv.le hvI.2
    rw [h3] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (h1.trans h2)
  refine ⟨u, v, huI.1, huv, hvI.2, hlen, hband, ?_⟩
  intro t ht
  have hvu : 0 < v - u := by linarith
  have htI : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htL : t ∈ Icc 0 L := ⟨huI.1.trans htI.1, htI.2.trans hvI.2⟩
  have huL : u ∈ Icc 0 L := ⟨huI.1, huv.le.trans hvI.2⟩
  have hvL : v ∈ Icc 0 L := ⟨huI.1.trans huv.le, hvI.2⟩
  have hbpos : 0 < b := by linarith
  -- central separation from `Q u` and `Q v` (Lemma 13.13 at the two ends)
  have hq0 : 0 ≤ (C / (1 + C)) ^ n₁ := pow_nonneg (div_nonneg hC (by linarith)) _
  have hoccL : (C / (1 + C)) ^ n₁ * L < (v - u) / 4 := by
    have h1 : (C / (1 + C)) ^ n₁ * L ≤ (C / (1 + C)) ^ n₁ * Lcap * sR := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcap hq0
    have h2 : (C / (1 + C)) ^ n₁ * Lcap * sR < ℓ / 4 * sR := mul_lt_mul_of_pos_right hocc hsR
    nlinarith
  have hrN : 0 ≤ r₀ / b ^ N₁ := div_nonneg hr₀.le (pow_pos hbpos _).le
  have hsep : ∀ w ∈ ({u, v} : Set ℝ), ρ * R ≤ dist (Q t : Space d) (Q w : Space d) := by
    intro w hw
    have hwL : w ∈ Icc 0 L := by rcases hw with rfl | rfl; exacts [huL, hvL]
    have hwb := hband w (by rcases hw with rfl | rfl; exacts [⟨le_rfl, huv.le⟩, ⟨huv.le, le_rfl⟩])
    have hfar : (v - u) / 4 ≤ |t - w| := by
      rcases hw with rfl | rfl
      · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
      · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont (P w) N₁ n₁
      (hshell₁ (P w) (by linarith [hwb.1]) (by linarith [hwb.2]))
      (by
        have h1 : cubicalRadius (P w) - cubicalRadius (P 0) ≤ cubicalRadius (P 0 - P w) :=
          hrev' _ _
        have h2 : cubicalRadius (P 0) ≤ 5 * R / 4 := hx
        exact le_trans (by linarith [hwb.1]) h1)
      (by
        have h1 : cubicalRadius (P L) - cubicalRadius (P w) ≤ cubicalRadius (P L - P w) :=
          hrev _ _
        have h2 : 7 * R / 4 ≤ cubicalRadius (P L) := hy
        exact le_trans (by linarith [hwb.2]) h1)
    have hnot : (Q t : Space d) ∉ HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁) := by
      intro hin
      have hwin : P w ∈ HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁) := by
        rw [t18pdc3a_mem_cbox_iff hrN, sub_self]
        exact (t18pdc3a_cubicalRadius_le_norm 0).trans (by rw [norm_zero]; exact hrN)
      have hv1 : w ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) :=
        ⟨hwL, hwin⟩
      have hv2 : t ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) :=
        ⟨htL, hin⟩
      have e1 := S15.sub_le_visitSpan hv1 hv2
      have e2 := S15.sub_le_visitSpan hv2 hv1
      have : |t - w| ≤ S15.visitSpan P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) := by
        rcases le_total w t with h | h
        · rw [abs_of_nonneg (by linarith)]; exact e1
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hpow : (C / (1 + C)) ^ n₁ * L < (v - u) / 4 := hoccL
      linarith
    exact hρsep.trans (t18pdc3a_lt_dist_of_notMem_cbox hrN hnot).le
  -- clearance of the crossing portion
  have hclear : ∀ τ ∈ Icc u v, ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q τ : Space d) y := by
    intro τ hτ y hy
    have hb' := hband τ hτ
    have hd := t18pdc3a_cubicalRadius_sub_le_dist (Q τ : Space d) y
    simp only [cappedConstraint, Set.mem_ofPred_eq, hcr, not_and_or, not_le] at hy
    have h98 : ρ * R ≤ 9 / 8 * R := mul_le_mul_of_nonneg_right hρ98 hR.le
    rcases hy with hy | hy
    · have := hrev (Q τ : Space d) y; simp only [P] at hb'; linarith
    · have := hrev' (Q τ : Space d) y; simp only [P] at hb'; linarith
  -- the capped span event on the shifted sub-geodesic `[u, v]`
  have hfin : A.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L) ≠ ⊤ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q u v :=
    constrained_geodesic_subconstraint A (subset_refl _) Q hgeo hfin huI.1 huv.le hvI.2
  have hshift := constrainedGeodesic_shift A _ hsub
  have huvI : Icc u v ⊆ Icc 0 L := Icc_subset_Icc huI.1 hvI.2
  have hunit' : HasUnitSpeedOn (A.pt ∘ fun τ => (Q (τ + u) : Space d)) (Icc 0 (v - u)) := by
    have hu : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc (0 + u) (v - u + u)) := by
      rw [zero_add, sub_add_cancel]
      exact hasUnitSpeedOn_restrict hunit huvI (fun _ _ => rfl)
    exact hasUnitSpeedOn_comp_add hu
  have hmaps : ∀ τ ∈ Icc 0 (v - u), τ + u ∈ Icc u v :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclear' : ∀ τ ∈ Icc 0 (v - u), ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q (τ + u) : Space d) y :=
    fun τ hτ y hy => hclear _ (hmaps τ hτ) y hy
  have ht' : t - u ∈ Icc ((v - u) / 4) (3 * (v - u) / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : t - u + u = t := by ring
  have e2 : (0 : ℝ) + u = u := by ring
  have e3 : v - u + u = v := by ring
  have hsep0' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (0 + u) : Space d) := by
    rw [e1, e2]; exact hsep u (by simp)
  have hsepL' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (v - u + u) : Space d) := by
    rw [e1, e3]; exact hsep v (by simp)
  have hcap' : v - u ≤ Lcap * sR := by linarith [huI.1, hvI.2]
  have hS := hspan (v - u) (fun τ => Q (τ + u)) hshift hunit' hcap' hclear' (t - u) ht' hsep0'
    hsepL'
  simp only [e1] at hS
  -- the half-density of working labels at `Q t`
  have hloc := hhalf _ (Q t).2
  -- counting: a working level `j` with `j + 1` span-good
  set W := scaleWin ε R with hWdef
  have hWfin : W.Finite := s4c_scaleWin_finite hε hR
  set G₀ : Set ℤ := {j ∈ W ∩ G | ∃ z : Space d,
    cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ Work z j} with hG₀
  set G₁ : Set ℤ := {j ∈ W ∩ G | ∃ z : Space d,
    cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ Work z j ∧ Env (gOf j z) (j + 1)}
    with hG₁
  set G₃ : Set ℤ := {j ∈ W | ¬ ∀ z : Space d, cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 →
    Work z j → Env (gOf j z) (j + 1)} with hG₃
  have hG₀sub : G₀ ⊆ G₁ ∪ G₃ := by
    intro j ⟨hjWG, z, hz, hw⟩
    by_cases hall : ∀ z : Space d, cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 →
        Work z j → Env (gOf j z) (j + 1)
    · exact Or.inl ⟨hjWG, z, hz, hw, hall z hz hw⟩
    · exact Or.inr ⟨hjWG.1, hall⟩
  have hG₀le : G₀.ncard ≤ G₁.ncard + G₃.ncard :=
    (Set.ncard_le_ncard hG₀sub ((hWfin.subset fun j hj => hj.1.1).union
      (hWfin.subset fun j hj => hj.1))).trans (Set.ncard_union_le _ _)
  set G₂ : Set ℤ := {j ∈ W | ¬ SpanGood s AH (fun τ => (Q (τ + u) : Space d)) (v - u)
    (Q t : Space d) ((64 : ℝ) ^ j)} with hG₂
  have hWG : (W.ncard : ℝ) < 4 * ((W ∩ G).ncard : ℝ) := by
    have := hdens; unfold T18PDbMarginalDenseAt at this; linarith
  have hWG' : W.ncard < 4 * (W ∩ G).ncard := by exact_mod_cast hWG
  have hcount : G₂.ncard + 1 < G₁.ncard := by
    have h1 : 16 * G₂.ncard ≤ W.ncard := hS
    have h2 : (W ∩ G).ncard ≤ 2 * G₀.ncard := hloc
    have h3 : 32 * G₃.ncard ≤ W.ncard := hchainPt _ (Q t).2
    omega
  obtain ⟨j, hj₁, hjW, hj₂⟩ := t18pdc3a_level_of_counts_shift hWfin
    (fun j hj => hj.1.1) (fun j hj => hj.1) (t18pdc3a_top_ncard_le_one) hcount
  obtain ⟨hjWG, z, hz, hw, henv⟩ := hj₁
  have hgood : SpanGood s AH (fun τ => (Q (τ + u) : Space d)) (v - u) (Q t : Space d)
      ((64 : ℝ) ^ (j + 1)) := by
    by_contra hc; exact hj₂ ⟨hjW, hc⟩
  obtain ⟨hzg, hlow⟩ := hWork z j hw
  set g := gOf j z with hgdef
  -- scale bookkeeping
  have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hj0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hjε : (64 : ℝ) ^ (j + 1) ≤ ε * R := hjW.2
  have hεR : ε * R ≤ R / 8 := by nlinarith
  have htg : cubicalRadius ((Q t : Space d) - g) < (64 : ℝ) ^ (j + 1) / 2 := by
    have := cubicalRadius_sub_le (Q t : Space d) z g
    rw [h64]; linarith
  have htg' : cubicalRadius ((Q t : Space d) - g) < R / 16 := by linarith
  have htb := hband t htI
  have hg1 : 21 * R / 16 < cubicalRadius g := by
    have := hrev (Q t : Space d) g; simp only [P] at htb; linarith
  have hg2 : cubicalRadius g < 27 * R / 16 := by
    have := hrev' (Q t : Space d) g; simp only [P] at htb; linarith
  have hg0 : R / 16 < cubicalRadius ((Q 0 : Space d) - g) := by
    have := hrev' (Q 0 : Space d) g; linarith
  have hgL : R / 16 < cubicalRadius ((Q L : Space d) - g) := by
    have := hrev (Q L : Space d) g; linarith
  refine ⟨j, g, ⟨⟨hjWG, hjW, z, hw, rfl⟩, htg, hlow, ?_, hg0, hgL, by linarith, by linarith, ?_⟩, henv,
    z, hz, rfl⟩
  · -- Lemma 13.14's span envelope at the label, on `[u, v]`
    intro t₁ h₁ t₂ h₂ hv₁ hv₂
    have h₁' : t₁ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    have h₂' : t₂ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have f₁ : t₁ - u + u = t₁ := by ring
    have f₂ : t₂ - u + u = t₂ := by ring
    have hv₁' : cubicalRadius ((Q (t₁ - u + u) : Space d) - g) ≤ 3 * (64 : ℝ) ^ (j + 1) := by
      rw [f₁]; exact hv₁
    have hv₂' : cubicalRadius ((Q (t₂ - u + u) : Space d) - g) ≤ 3 * (64 : ℝ) ^ (j + 1) := by
      rw [f₂]; exact hv₂
    have := hgood g htg (t₁ - u) h₁' (t₂ - u) h₂' hv₁' hv₂'
    linarith
  · -- Lemma 13.13's mesoscopic window at the label
    have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont g N₂ n₂
      (hshell₂ g (by linarith) (by linarith)) (by linarith) (by linarith)
    obtain ⟨t₁, t₂, h12, hlen12, hwin⟩ := t18pdc3a_window_of_visitSpan hsp
    refine ⟨t₁, t₂, h12, hlen12, fun τ hτ hτg => hwin τ hτ ?_⟩
    exact (t18pdc3a_mem_cbox_iff (div_nonneg hr₀.le (pow_pos hbpos _).le)).2 hτg


/-- **(V) from the stored visit** (`gOf = id`): if every label `i` of `S0` was selected at a time
`t ∈ [0, L]` with `|P t − i.1|_∞ < 64^{i.2.1}/2`, then `T18O13DeepVisit` holds on `S0`
(`64^j/2 = r/128 < r/4`, `r = 64^{j+1}`). -/
theorem o16c7_deepVisit_of_labels {d : ℕ} (P : ℝ → Space d) (L : ℝ) (S0 : Finset (T18C4Lab d))
    (h : ∀ i ∈ S0, ∃ t ∈ Icc 0 L, cubicalRadius (P t - i.1) < (64 : ℝ) ^ i.2.1 / 2) :
    ∀ i ∈ S0, ∃ τ ∈ Icc 0 L, cubicalRadius (P τ - i.1) < t18c4radR i / 4 := by
  intro i hi
  obtain ⟨t, ht, hlt⟩ := h i hi
  refine ⟨t, ht, lt_of_lt_of_le hlt ?_⟩
  have hj : (0 : ℝ) < (64 : ℝ) ^ i.2.1 := zpow_pos (by norm_num) _
  have h64 : t18c4radR i = 64 * (64 : ℝ) ^ i.2.1 := by
    unfold t18c4radR; rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  rw [h64]; linarith

/-- The deep visit is exactly O13's (V) for the C7 labels (same statement, `T18O13DeepVisit` unfolded). -/
theorem o16c7_deepVisit_iff {p : Parameters} (P : ℝ → Space p.d) (L : ℝ) (S0 : Finset (T18C4Lab p.d)) :
    T18O13DeepVisit p P L S0 ↔ ∀ i ∈ S0, ∃ τ ∈ Icc 0 L, cubicalRadius (P τ - i.1) < t18c4radR i / 4 :=
  Iff.rfl

end PositiveQMetric

#print axioms PositiveQMetric.T18F4RecountC7c.of_landed
#print axioms PositiveQMetric.T18F4RecountC7c.of_b
#print axioms PositiveQMetric.o16c7_labelGeometryEnvV
#print axioms PositiveQMetric.o16c7_deepVisit_of_labels
#print axioms PositiveQMetric.o16c7_deepVisit_iff
