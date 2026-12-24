import AlmostSureLFPP.SkelC1
import NonposCharge.Proofs.S11BindBasic
import PositiveQMetric.S12.OriginalSpaceExtraction

/-!
# Step J11(b): no micro-atoms if the limit is a metric

`intDist_le_of_epi`: if `F_n → D` in the lsc topology and `P_n` are curves in a compact set `K` with ends `→ x, y` and `F_n`-lengths `≤ c_n → c`, then `D(x,y;K) ≤ c`. `main_b : Skel.StJ11b d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (lfppLen IsPiecewiseC1Path fieldLfppMetric)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Atm

variable {d : ℕ}

/-- `EpiConverges` in the words of the compactness theorems of `PositiveQMetric`. -/
theorem epi_input {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => weightedDistanceIn ψ (φ n) univ p.1 p.2) D) :
    EpigraphConvergenceInput (fun n => pathMet ψ (φ n)) D.toExtMetric := by
  have hm : ∀ f : ℕ → ℝ≥0∞, ((liminf f atTop : ℝ≥0∞) : EReal) = liminf (fun n => (f n : EReal)) atTop := fun f =>
    EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt _ continuous_coe_ennreal_ereal.continuousAt
  have e : ∀ n p, pathMet ψ (φ n) p = weightedDistanceIn ψ (φ n) univ p.1 p.2 := fun n p => pathMet_apply _ _ _ _
  refine ⟨fun p q hp => ?_, fun q => ?_⟩
  · simp only [e]
    rw [← hm]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (h.1 p q hp)
  · obtain ⟨p, hp, hF⟩ := h.2 q
    refine ⟨p, hp, ?_⟩
    simp only [e]
    exact continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hF

/-- Limits of curves of bounded length in a compact set. -/
theorem intDist_le_of_epi {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (hD : EpigraphConvergenceInput (fun n => pathMet ψ (φ n)) D.toExtMetric) {K : Set (Space d)} (hK : IsCompact K)
    {x y : ℕ → Space d} {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) {c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 c₀))
    (h : ∀ n, NonposCharge.intDist (pathMet ψ (φ n)) K (x n) (y n) ≤ c n) : NonposCharge.intDist D.toExtMetric K x₀ y₀ ≤ c₀ := by
  refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
  rcases eq_or_ne C ∞ with rfl | hC'
  · exact le_top
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds hC))
  have hs : StrictMono fun n : ℕ => n + N := fun m n h => Nat.add_lt_add_right h N
  choose l P hl hPK h0 h1 hlc hlip using fun n : ℕ => exists_unit_path ((h (n + N)).trans_lt (hN (n + N) (Nat.le_add_left _ _)))
  let M : ℝ≥0 := C.toNNReal
  have hM : (M : ℝ≥0∞) = C := ENNReal.coe_toNNReal hC'
  let R : ℕ → ℝ → Space d := fun n s => P n (l n * s)
  have hmem : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, l n * s ∈ Icc 0 (l n) := fun n s hs => ⟨mul_nonneg (hl n) hs.1, mul_le_of_le_one_right (hl n) hs.2⟩
  have hR : ∀ n, LipschitzOnWith M ((pathMet ψ (φ (n + N))).pt ∘ R n) (Icc 0 1) := fun n s hs t ht => by
    have h2 := hlip n _ (hmem n s hs) _ (hmem n t ht)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hl n), ENNReal.ofReal_mul (hl n)] at h2
    rw [hM, edist_dist, Real.dist_eq]
    exact h2.trans (mul_le_mul_left (hlc n).le _)
  obtain ⟨θ, hθ, Q, hQ, hQK, hlim, hlen⟩ := compactPathExtractionInput_of_epigraph D (fun n => pathMet ψ (φ n)) (fun n => S11.continuous_contExtMetric_val _) hD _ hs K hK M R
    (fun n => ⟨zero_le_one, (hR n).continuousOn⟩) (fun n s hs => hPK n (hmem n s hs)) hR
  have hθ' : Tendsto (fun n => θ n + N) atTop atTop := hs.tendsto_atTop.comp hθ.tendsto_atTop
  have e0 : Q 0 = x₀ := tendsto_nhds_unique (hlim.tendsto_at (left_mem_Icc.2 zero_le_one)) ((hx.comp hθ').congr fun n => by simp [R, h0])
  have e1 : Q 1 = y₀ := tendsto_nhds_unique (hlim.tendsto_at (right_mem_Icc.2 zero_le_one)) ((hy.comp hθ').congr fun n => by simp [R, h1])
  rw [← e0, ← e1]
  refine (intDist_le_len hQ hQK).trans (hlen.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)))
  have h3 := (hR (θ n)).comp_eVariationOn_le (g := id) (s := Icc 0 1) (mapsTo_id _)
  rw [eVariationOn_id_Icc, hM] at h3
  exact h3.trans (by simp)

/-- The two notions of length of the libraries agree. -/
theorem pathMet_len_eq (ψ : ℝ) (φ : C(Space d, ℝ)) (P : ℝ → Space d) (u v : ℝ) : (pathMet ψ φ).len P u v = (fieldLfppMetric ψ φ).len P u v :=
  iSup_congr fun _ => Finset.sum_congr rfl fun _ _ => (S11.isometry_contToSpace (fieldLfppMetric ψ φ) _ _).symm

/-- The length of a piece of a piecewise `C¹` path is at most its mass. -/
theorem intDist_le_wTime {ψ : ℝ} {φ : C(Space d, ℝ)} {P : ℝ → Space d} {x y : Space d} (hP : IsPiecewiseC1Path P x y) {K : Set (Space d)} (hK : MapsTo P (Icc 0 1) K) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
    NonposCharge.intDist (pathMet ψ φ) K (P u) (P v) ≤ Skel.wTime ψ φ P (Icc u v) := by
  have hs : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc h0 h1
  refine (intDist_le_len ((pathMet_isCurve_iff ψ φ P u v).2 ⟨huv, hP.continuousOn.mono hs⟩) (hK.mono_left hs)).trans ?_
  rw [Skel.wTime, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hs]
  exact (pathMet_len_eq ψ φ P u v).trans_le (HigherDimLQGMetric.fieldLfppMetric_len_le_lfppLen φ hP h0 h1)

theorem wTime_ac (ψ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) : Skel.wTime ψ φ P ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

/-- The length measure on the times has no atoms: this is the hypothesis on `μ` in `Skel.StJ11a`. -/
theorem wTime_nullSingleton (ψ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) : NullSingletonClass (Skel.wTime ψ φ P) :=
  ⟨fun _ => wTime_ac ψ φ P Real.volume_singleton⟩

/-- An atom of mass `> η`: the first and the last visit to the cube. -/
theorem atom_split {ψ : ℝ} {φ : C(Space d, ℝ)} {P : ℝ → Space d} {x y : Space d} (hP : IsPiecewiseC1Path P x y) {z : Space d} {e : ℝ} {η : ℝ≥0∞} (h : η < Skel.wTime ψ φ P {t | P t ∈ cbox z e}) :
    ∃ u v, 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧ (∀ i, |P u i - P v i| ≤ 2 * e) ∧ Skel.wTime ψ φ P (Icc 0 u) + Skel.wTime ψ φ P (Icc v 1) + η ≤ lfppLen ψ φ P := by
  set μ := Skel.wTime ψ φ P with hμ
  have htot : μ (Icc 0 1) = lfppLen ψ φ P := by
    rw [hμ, Skel.wTime, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, inter_self]; rfl
  have hout : μ (Icc 0 1)ᶜ = 0 := (withDensity_absolutelyContinuous _ _) (by rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])
  set E := Icc 0 1 ∩ P ⁻¹' cbox z e with hE
  have hc : IsCompact E := isCompact_Icc.of_isClosed_subset (hP.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isClosed_cbox z e)) inter_subset_left
  have hEη : η < μ E := h.trans_le (by
    refine (measure_mono (t := E ∪ (Icc 0 1)ᶜ) fun t ht => ?_).trans ((measure_union_le _ _).trans (by rw [hout, add_zero]))
    by_cases h1 : t ∈ Icc (0 : ℝ) 1
    · exact .inl ⟨h1, ht⟩
    · exact .inr h1)
  have hne : E.Nonempty := nonempty_of_measure_ne_zero (zero_le.trans_lt hEη).ne'
  have hu := hc.sInf_mem hne
  have hv := hc.sSup_mem hne
  have huv : sInf E ≤ sSup E := csInf_le hc.bddBelow hv
  refine ⟨sInf E, sSup E, hu.1.1, huv, hv.1.2, fun i => ?_, ?_⟩
  · have h1 := hu.2 i
    have h2 := hv.2 i
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · set u := sInf E
    set v := sSup E
    have hn : ∀ s : ℝ, μ {s} = 0 := fun s => wTime_ac ψ φ P Real.volume_singleton
    have e1 : μ (Icc 0 u) = μ (Ico 0 u) := by
      refine le_antisymm ((measure_mono (t := Ico 0 u ∪ {u}) fun t ht => ?_).trans ((measure_union_le _ _).trans (by rw [hn, add_zero]))) (measure_mono Ico_subset_Icc_self)
      rcases ht.2.lt_or_eq with h1 | h1
      · exact .inl ⟨ht.1, h1⟩
      · exact .inr h1
    have e2 : μ (Icc v 1) = μ (Ioc v 1) := by
      refine le_antisymm ((measure_mono (t := Ioc v 1 ∪ {v}) fun t ht => ?_).trans ((measure_union_le _ _).trans (by rw [hn, add_zero]))) (measure_mono Ioc_subset_Icc_self)
      rcases ht.1.lt_or_eq with h1 | h1
      · exact .inl ⟨h1, ht.2⟩
      · exact .inr h1.symm
    have h3 : η ≤ μ (Icc u v) := hEη.le.trans (measure_mono fun t ht => ⟨csInf_le hc.bddBelow ht, le_csSup hc.bddAbove ht⟩)
    have d1 : Disjoint (Ico 0 u) (Ioc v 1) := disjoint_left.2 fun t h1 h2 => (h1.2.trans_le huv).not_gt h2.1
    have d2 : Disjoint (Ico 0 u ∪ Ioc v 1) (Icc u v) := disjoint_left.2 fun t h1 h2 => by
      rcases h1 with h1 | h1
      · exact h1.2.not_ge h2.1
      · exact h1.1.not_ge h2.2
    rw [e1, e2, ← htot]
    calc _ ≤ μ (Ico 0 u) + μ (Ioc v 1) + μ (Icc u v) := by gcongr
      _ = μ (Ico 0 u ∪ Ioc v 1 ∪ Icc u v) := by rw [measure_union d2 measurableSet_Icc, measure_union d1 measurableSet_Ioc]
      _ ≤ _ := measure_mono (union_subset (union_subset (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hu.1.2)) (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hv.1.1))) (Icc_subset_Icc hu.1.1 hv.1.2))

/-- **J11(b).** -/
theorem main_b (d : ℕ) : Skel.StJ11b d := by
  intro ψ _ φ D hD R A B hA hB hAR hBR hfin hlim Q x y δ hQ hδ e he
  have hD' := epi_input hD
  have hK : IsCompact (cbox (0 : Space d) R) := NonposCharge.isCompact_cbox _ _
  set ℓ := intSetDist D.toExtMetric (cbox 0 R) A B
  set W : ℕ → ℝ≥0∞ := fun n => weightedSetDistanceIn ψ (φ n) (cbox 0 R) A B
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_contra hcon
  obtain ⟨θ, hθ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  simp only [not_le, lt_iSup_iff] at hbad
  choose z hz using hbad
  choose u v hu huv hv hPuv hsum using fun k => atom_split (hQ (θ k)).2.2.1 (hz k)
  -- all quantities converge along a subsequence
  let a : ℕ → ℝ≥0∞ := fun k => Skel.wTime ψ (φ (θ k)) (Q (θ k)) (Icc 0 (u k))
  let b : ℕ → ℝ≥0∞ := fun k => Skel.wTime ψ (φ (θ k)) (Q (θ k)) (Icc (v k) 1)
  have hcomp : IsCompact ((A ×ˢ B) ×ˢ (cbox (0 : Space d) R ×ˢ (univ : Set (ℝ≥0∞ × ℝ≥0∞)))) := (hA.prod hB).prod (hK.prod isCompact_univ)
  obtain ⟨⟨⟨x₀, y₀⟩, p, α, β⟩, hmem, κ, hκ, hconv⟩ := hcomp.tendsto_subseq (x := fun k => ((x (θ k), y (θ k)), (Q (θ k) (u k), a k, b k)))
    fun k => ⟨⟨(hQ _).1, (hQ _).2.1⟩, (hQ _).2.2.2.1 ⟨hu k, (huv k).trans (hv k)⟩, mem_univ _⟩
  have hθκ : StrictMono (θ ∘ κ) := hθ.comp hκ
  have cx : Tendsto (fun k => x (θ (κ k))) atTop (𝓝 x₀) := hconv.fst_nhds.fst_nhds
  have cy : Tendsto (fun k => y (θ (κ k))) atTop (𝓝 y₀) := hconv.fst_nhds.snd_nhds
  have cp : Tendsto (fun k => Q (θ (κ k)) (u (κ k))) atTop (𝓝 p) := hconv.snd_nhds.fst_nhds
  have ca : Tendsto (fun k => a (κ k)) atTop (𝓝 α) := hconv.snd_nhds.snd_nhds.fst_nhds
  have cb : Tendsto (fun k => b (κ k)) atTop (𝓝 β) := hconv.snd_nhds.snd_nhds.snd_nhds
  have ce : Tendsto (fun k => 2 * e (θ (κ k))) atTop (𝓝 0) := by simpa using (he.comp hθκ.tendsto_atTop).const_mul 2
  have cq : Tendsto (fun k => Q (θ (κ k)) (v (κ k))) atTop (𝓝 p) := by
    refine (PiLp.homeomorph 2 _).isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => ?_)
    have h1 : Tendsto (fun k => Q (θ (κ k)) (u (κ k)) i) atTop (𝓝 (p i)) := ((PiLp.continuous_apply 2 _ i).tendsto p).comp cp
    have h2 : Tendsto (fun k => Q (θ (κ k)) (u (κ k)) i - Q (θ (κ k)) (v (κ k)) i) atTop (𝓝 0) := squeeze_zero_norm (fun k => hPuv (κ k) i) ce
    have h3 := h1.sub h2
    simp only [sub_sub_cancel, sub_zero] at h3
    exact h3
  -- the two outer pieces
  have hD₂ : EpigraphConvergenceInput (fun k => pathMet ψ (φ (θ (κ k)))) D.toExtMetric := hD'.comp_strictMono hθκ
  have i1 : NonposCharge.intDist D.toExtMetric (cbox 0 R) x₀ p ≤ α := intDist_le_of_epi hD₂ hK cx cp ca fun k => by
    have h1 := intDist_le_wTime (ψ := ψ) (φ := φ (θ (κ k))) (hQ (θ (κ k))).2.2.1 (hQ _).2.2.2.1 le_rfl (hu (κ k)) ((huv _).trans (hv _))
    rwa [(hQ (θ (κ k))).2.2.1.source] at h1
  have i2 : NonposCharge.intDist D.toExtMetric (cbox 0 R) p y₀ ≤ β := intDist_le_of_epi hD₂ hK cq cy cb fun k => by
    have h1 := intDist_le_wTime (ψ := ψ) (φ := φ (θ (κ k))) (hQ (θ (κ k))).2.2.1 (hQ _).2.2.2.1 ((hu (κ k)).trans (huv _)) (hv (κ k)) le_rfl
    rwa [(hQ (θ (κ k))).2.2.1.target] at h1
  have hℓ : ℓ ≤ α + β := ((iInf₂_le x₀ hmem.1.1).trans (iInf₂_le y₀ hmem.1.2)).trans ((Bind.intDist_triangle _ _ x₀ p y₀).trans (add_le_add i1 i2))
  -- the total length
  have hup : α + β + η ≤ ℓ := by
    refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
    obtain ⟨C', h1, h2⟩ := exists_between hC
    have h3 : ∀ᶠ n in atTop, W n < C' := eventually_lt_of_limsup_lt (hlim.trans_lt h1)
    have h4 : Tendsto (fun k => C' + δ (θ (κ k))) atTop (𝓝 C') := by simpa using tendsto_const_nhds.add (hδ.comp hθκ.tendsto_atTop)
    refine (le_of_tendsto_of_tendsto ((ca.add cb).add_const η) h4 ?_).trans h2.le
    filter_upwards [hθκ.tendsto_atTop.eventually h3] with k hk
    exact ((hsum (κ k)).trans (hQ _).2.2.2.2).trans (add_le_add hk.le le_rfl)
  exact ((ENNReal.lt_add_right hfin.ne hη.ne').trans_le ((add_le_add hℓ le_rfl).trans hup)).false

end AlmostSureLFPP.Atm
