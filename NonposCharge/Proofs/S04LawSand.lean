import NonposCharge.Defs.S12b
import NonposCharge.Checks.S10
import NonposCharge.Proofs.S09Loc
import NonposCharge.Proofs.S04LawCube

/-!
# Lemma 12.9 (`lem:sandwich`), sandwich

`sandwich_families` is the statement of the text. The route is that of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The inclusion `F₀ × F₀ → F × F` for `F₀ ⋐ F`. -/
def incl {F F₀ : Polycube d} (h : F₀.Inside F) (p : F₀.1 × F₀.1) : F.1 × F.1 :=
  (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩)

theorem continuous_incl {F F₀ : Polycube d} (h : F₀.Inside F) : Continuous (incl h) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

/-- **Lemma 12.9(a)**, first assertion. -/
theorem sandwich_limit {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {Dk : ℕ → ExtMetric (Space d)} {Mk : ℕ → FamLSC d}
    {M : FamLSC d} (hDk : ∀ k, IsLocallyRegular (Dk k)) (hMk : ∀ k, Mk k ∈ sandwichSet (Dk k))
    (h1 : ∀ F, Tendsto (fun k => (Dk k).fam F) atTop (𝓝 (D.fam F))) (h2 : ∀ F, Tendsto (fun k => Mk k F) atTop (𝓝 (M F))) :
    M ∈ sandwichSet D := by
  refine ⟨fun F p => ?_, fun F F₀ h p => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := ((lscOn_tendsto_iff _ _ _).1 (h2 F)).2 p
    rw [← hD.fam_apply F p, ← hq'.liminf_eq]
    refine (((lscOn_tendsto_iff _ _ _).1 (h1 F)).1 q p hq).trans (liminf_le_liminf (Eventually.of_forall fun k => ?_))
    change (Dk k).fam F (q k) ≤ Mk k F (q k)
    rw [(hDk k).fam_apply]
    exact (hMk k).1 F (q k)
  · obtain ⟨q, hq, hq'⟩ := ((lscOn_tendsto_iff _ _ _).1 (h1 F₀)).2 p
    rw [← hD.fam_apply F₀ p, ← hq'.liminf_eq]
    refine (((lscOn_tendsto_iff _ _ _).1 (h2 F)).1 (fun k => incl h (q k)) (incl h p) (((continuous_incl h).tendsto p).comp hq)).trans
      (liminf_le_liminf (Eventually.of_forall fun k => ?_))
    change Mk k F (incl h (q k)) ≤ (Dk k).fam F₀ (q k)
    rw [(hDk k).fam_apply]
    exact (hMk k).2 F F₀ h (q k)

/-- `𝒦(D)` is compact. -/
theorem isCompact_sandwichSet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : IsCompact (sandwichSet D) :=
  IsClosed.isCompact <| IsSeqClosed.isClosed fun _ _ hM h =>
    sandwich_limit hD (fun _ => hD) hM (fun _ => tendsto_const_nhds) fun F => tendsto_pi_nhds.1 h F

/-- **Lemma 12.9(a)**, last assertion. -/
theorem sandwich_iInf {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {M : FamLSC d} (hM : M ∈ sandwichSet D) {U : Set (Space d)}
    (hU : IsOpen U) (x y : Space d) :
    ⨅ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U) (hx : x ∈ F.1) (hy : y ∈ F.1), M F (⟨x, hx⟩, ⟨y, hy⟩) = intDist D U x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun F => le_iInf fun hF => le_iInf fun hx => le_iInf fun hy =>
    (intDist_anti D hF x y).trans (hM.1 F (⟨x, hx⟩, ⟨y, hy⟩)))
  obtain ⟨l, P, hl, hPU, h0, h1, hlc, hlip⟩ := exists_unit_path hc
  have hP : D.IsCurve P 0 l := ⟨hl, (lip_iff.2 hlip).continuousOn⟩
  have hPc := isCurve_continuousOn hD hP
  obtain ⟨F₀, hF₀, hF₀U, hF₀c⟩ := exists_polycube (isCompact_Icc.image_of_continuousOn hPc)
    ((isConnected_Icc hl).image P hPc) hU hPU.image_subset
  obtain ⟨F, hF, hFU, -⟩ := exists_polycube F₀.isCompact hF₀c hU hF₀U
  have hx : x ∈ (F₀ : Set (Space d)) := interior_subset (hF₀ ⟨0, left_mem_Icc.2 hl, h0⟩)
  have hy : y ∈ (F₀ : Set (Space d)) := interior_subset (hF₀ ⟨l, right_mem_Icc.2 hl, h1⟩)
  refine lt_of_le_of_lt (iInf_le_of_le F <| iInf_le_of_le hFU <| iInf_le_of_le (interior_subset (hF hx)) <|
    iInf_le_of_le (interior_subset (hF hy)) <| (hM.2 F F₀ hF (⟨x, hx⟩, ⟨y, hy⟩)).trans ?_) hlc
  have h := intDist_le_len (D := D) hP (fun t ht => interior_subset (hF₀ ⟨t, ht, rfl⟩) : MapsTo P (Icc 0 l) (F₀ : Set (Space d)))
  rw [h0, h1] at h
  exact h.trans ((len_le_of_lip (lip_iff.2 hlip)).trans (by rw [sub_zero]))

/-- Every sequence in `∏_F LSC(F)` has a convergent subsequence, and its limit is a cluster point of the sequence. -/
theorem exists_subseq_fam (dn : ℕ → FamLSC d) : ∃ (M : FamLSC d) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (dn ∘ φ) atTop (𝓝 M) := by
  obtain ⟨M, -, φ, hφ, h⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (dn n)
  exact ⟨M, φ, hφ, h⟩

/-- **Lemma 12.9(b)**. -/
theorem sandwich_lowerLim {D : ExtMetric (Space d)} {dn : ℕ → FamLSC d}
    (h : ∀ M, MapClusterPt M atTop dn → M ∈ sandwichSet D) : lowerLim dn ∈ sandwichSet D := by
  have hclus : ∀ {M : FamLSC d} {φ : ℕ → ℕ}, StrictMono φ → Tendsto (dn ∘ φ) atTop (𝓝 M) → M ∈ sandwichSet D :=
    fun hφ hM => h _ (hM.mapClusterPt.of_comp hφ.tendsto_atTop)
  refine ⟨fun F p => le_of_forall_gt_imp_ge_of_dense fun c hc => ?_, fun F F₀ hF p => ?_⟩
  · -- points `q_j → p` with `d_{φ j}^F(q_j) < c`
    have hfr : ∀ j : ℕ, ∃ᶠ n in atTop, ∃ q : F.1 × F.1, (q.1 : Space d) ∈ obox (p.1 : Space d) (1 / (j + 1 : ℝ)) ∧
        (q.2 : Space d) ∈ obox (p.2 : Space d) (1 / (j + 1 : ℝ)) ∧ dn n F q < c := fun j => by
      have h1 : liminf (fun n => nearInf (F : Set (Space d)) (dn n F) (p.1, p.2) (1 / (j + 1 : ℝ))) atTop < c := by
        refine lt_of_le_of_lt ?_ hc
        rw [lowerLim_apply]
        exact le_iSup₂_of_le (1 / (j + 1 : ℝ)) (by positivity) le_rfl
      refine (frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono fun n hn => ?_
      obtain ⟨q, hq⟩ := iInf_lt_iff.1 hn
      obtain ⟨hq1, hq⟩ := iInf_lt_iff.1 hq
      obtain ⟨hq2, hq⟩ := iInf_lt_iff.1 hq
      exact ⟨q, hq1, hq2, hq⟩
    obtain ⟨φ, hφ, hq⟩ := extraction_forall_of_frequently hfr
    choose q hq1 hq2 hqc using hq
    have hlim : ∀ (x : Space d) (u : ℕ → Space d), (∀ j : ℕ, u j ∈ obox x (1 / (j + 1 : ℝ))) → Tendsto u atTop (𝓝 x) := fun x u hu => by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨ϱ, hϱ, hs⟩ := exists_obox_sub (d := d) hε
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hϱ)] with j hj
      exact hs x (u j) fun i => (hu j i).trans hj
    have hqp : Tendsto q atTop (𝓝 p) :=
      (tendsto_subtype_rng.2 (hlim _ _ hq1)).prodMk_nhds (tendsto_subtype_rng.2 (hlim _ _ hq2))
    obtain ⟨M, ψ, hψ, hM⟩ := exists_subseq_fam (dn ∘ φ)
    refine ((hclus (hφ.comp hψ) hM).1 F p).trans ?_
    refine (((lscOn_tendsto_iff _ _ _).1 (tendsto_pi_nhds.1 hM F)).1 (q ∘ ψ) p (hqp.comp hψ.tendsto_atTop)).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall fun j => (hqc (ψ j)).le)).trans (liminf_const c).le
  · obtain ⟨M, φ, hφ, hM⟩ := exists_subseq_fam dn
    refine le_trans ?_ ((hclus hφ hM).2 F F₀ hF p)
    change lowerLim dn F (incl hF p) ≤ M F (incl hF p)
    rw [lowerLim_apply]
    obtain ⟨q, hq, hq'⟩ := ((lscOn_tendsto_iff _ _ _).1 (tendsto_pi_nhds.1 hM F)).2 (incl hF p)
    refine iSup₂_le fun r hr => ?_
    have hself : ∀ x : Space d, obox x r ∈ 𝓝 x := fun x =>
      (HigherDimLFPP.DGZ.isOpen_obox _ _).mem_nhds fun i => by simpa using hr
    have e1 : ∀ᶠ j in atTop, ((q j).1 : Space d) ∈ obox ((incl hF p).1 : Space d) r :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).comp hq (hself _)
    have e2 : ∀ᶠ j in atTop, ((q j).2 : Space d) ∈ obox ((incl hF p).2 : Space d) r :=
      ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hq (hself _)
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hfr : ∃ᶠ n in atTop, nearInf (F : Set (Space d)) (dn n F) ((incl hF p).1, (incl hF p).2) r ≤ c := by
      refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
      filter_upwards [e1, e2, hq'.eventually (gt_mem_nhds hc)] with j h1 h2 h3
      exact (iInf_le_of_le (q j) (iInf_le_of_le h1 (iInf_le _ h2))).trans h3.le
    exact liminf_le_of_frequently_le hfr (by isBoundedDefault)

set_option linter.unusedVariables false in
/-- **Lemma 12.9** (`lem:sandwich`), sandwich. The assumption `3 ≤ d` is not used. -/
theorem sandwich_families (hd : 3 ≤ d) (D : ExtMetric (Space d)) (hD : IsLocallyRegular D) :
    ((∀ (Dk : ℕ → ExtMetric (Space d)) (Mk : ℕ → FamLSC d) (M : FamLSC d), (∀ k, IsLocallyRegular (Dk k)) → (∀ k, Mk k ∈ sandwichSet (Dk k)) →
        (∀ F, Tendsto (fun k => (Dk k).fam F) atTop (𝓝 (D.fam F))) → (∀ F, Tendsto (fun k => Mk k F) atTop (𝓝 (M F))) → M ∈ sandwichSet D) ∧
      IsCompact (sandwichSet D) ∧
      ∀ M ∈ sandwichSet D, ∀ U : Set (Space d), IsOpen U → ∀ x ∈ U, ∀ y ∈ U,
        ⨅ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U) (hx : x ∈ F.1) (hy : y ∈ F.1), M F (⟨x, hx⟩, ⟨y, hy⟩) = intDist D U x y) ∧
    ∀ dn : ℕ → FamLSC d, (∀ M, MapClusterPt M atTop dn → M ∈ sandwichSet D) → lowerLim dn ∈ sandwichSet D :=
  ⟨⟨fun _ _ _ hDk hMk h1 h2 => sandwich_limit hD hDk hMk h1 h2, isCompact_sandwichSet hD,
    fun _ hM _ hU x _ y _ => sandwich_iInf hD hM hU x y⟩, fun _ h => sandwich_lowerLim h⟩

end NonposCharge.Proofs
