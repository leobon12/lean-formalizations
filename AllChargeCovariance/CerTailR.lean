import AllChargeCovariance.CerPerc
import NonposCharge.Proofs.S09ApxTail

/-!
# The certificate for `q > 0`, part 3b: the tail of `MeshGood`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal Pointwise

namespace AllChargeCovariance.Cer
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl S05Mta

variable {d : ℕ}

theorem labels_congr {L L' : LabelData d} (h1 : L.dom = L'.dom) (h2 : L.top = L'.top) (h3 : L.thr = L'.thr) (h4 : ∀ k n n', LAdj n n' → L.level k n n' = L'.level k n n')
    (h5 : ∀ k n, L.inter k n = L'.inter k n) : L.good = L'.good ∧ L.nice = L'.nice := by
  have hg : L.good = L'.good := by
    funext k; ext n
    simp only [LabelData.good, mem_ofPred_eq, h1, h3]
    exact forall_congr' fun _ => forall_congr' fun n' => forall_congr' fun hn => by rw [h4 k n n' hn]
  refine ⟨hg, ?_⟩
  funext k; ext n
  simp only [LabelData.nice, mem_ofPred_eq, h1, h2, h3, h5, hg]

/-- Both kinds of bad labels have small probability. -/
theorem label_prob' (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (L : Ω → LabelData d) {T : ℝ≥0∞} (hT : ∀ ω k, (L ω).thr k = T) {η : ℝ} (hη0 : 0 < η)
    (h : ∀ k n, (∀ n', LAdj n n' → P {ω | ¬ (L ω).level k n n' ≤ T} ≤ ENNReal.ofReal η) ∧ P {ω | ¬ (L ω).inter k n ≤ T} ≤ ENNReal.ofReal η) (k : ℕ) (n : Zd d) :
    P {ω | n ∉ (L ω).good k} ≤ ENNReal.ofReal ((3 ^ d + 1 + 5 ^ d * 3 ^ d) * η) ∧ P {ω | n ∉ (L ω).nice k} ≤ ENNReal.ofReal ((3 ^ d + 1 + 5 ^ d * 3 ^ d) * η) := by
  classical
  have hgood : ∀ k : ℕ, ∀ n : Zd d, P {ω | n ∉ (L ω).good k} ≤ ENNReal.ofReal (3 ^ d * η) := fun k n => by
    have hsub : {ω | n ∉ (L ω).good k} ⊆ ⋃ n' ∈ (Finset.Icc (fun i => n i - ((1 : ℕ) : ℤ)) (fun i => n i + ((1 : ℕ) : ℤ))).filter (LAdj n),
        {ω | ¬ (L ω).level k n n' ≤ T} := fun ω hω => by
      have h1 : ¬ (vtx k n ∈ (L ω).dom → ∀ n', LAdj n n' → (L ω).level k n n' ≤ (L ω).thr k) := hω
      push Not at h1
      obtain ⟨-, n', hn, hlt⟩ := h1
      rw [hT] at hlt
      exact mem_iUnion₂.2 ⟨n', Finset.mem_filter.2 ⟨mem_ball_iff.2 fun i => by simpa using abs_le_one_of_lAdj hn i, hn⟩, not_le.2 hlt⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n' hn' => (h k n).1 n' (Finset.mem_filter.1 hn').2).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ le_rfl
    have h2 := (Finset.card_filter_le (Finset.Icc (fun i => n i - ((1 : ℕ) : ℤ)) (fun i => n i + ((1 : ℕ) : ℤ))) (LAdj n)).trans_eq (card_ball n 1)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h2)
  refine ⟨(hgood k n).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have : 0 ≤ (1 + 5 ^ d * 3 ^ d) * η := by positivity
    linarith
  have hsub : {ω | n ∉ (L ω).nice k} ⊆ ({ω | n ∉ (L ω).good k} ∪ {ω | ¬ (L ω).inter k n ≤ T}) ∪
      ⋃ n' ∈ Finset.Icc (fun i => child n i - ((2 : ℕ) : ℤ)) (fun i => child n i + ((2 : ℕ) : ℤ)), {ω | n' ∉ (L ω).good (k + 1)} := fun ω hω => by
    by_contra hcon
    simp only [mem_union, not_or, mem_iUnion₂, not_exists, mem_ofPred_eq, not_not] at hcon
    refine hω ⟨hcon.1.1, fun _ => ⟨fun _ => by rw [hT]; exact hcon.1.2, fun n' hn' => hcon.2 n' (mem_ball_iff.2 fun i => ?_)⟩⟩
    exact_mod_cast (near_iff hd k n' (child n)).1 hn' i
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (hgood k n)
    (h k n).2)) ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n' _ => hgood (k + 1) n'))).trans ?_))
  rw [Finset.sum_const, card_ball, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) hη0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast; ring

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- One threshold for all edges. -/
theorem edges_prob (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (h1 : EdgeFinite K X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (top k : ℕ) (n : Zd d),
      (∀ n', LAdj n n' → P {ω | ¬ (meshLab ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) T top).level k n n' ≤ ENNReal.ofReal T} ≤ ENNReal.ofReal ε) ∧
        P {ω | ¬ (meshLab ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) T top).inter k n ≤ ENNReal.ofReal T} ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨Ti, hTi, hi⟩ := edge_prob hd hξ hX h1 (intVec_mem hd) hε
  let I : Finset (Zd d) := Finset.Icc (fun i => (0 : Zd d) i - ((1 : ℕ) : ℤ)) (fun i => (0 : Zd d) i + ((1 : ℕ) : ℤ))
  have hI : ∀ e : I, latPt (meshL d) e.1 ∈ obox (0 : Space d) (rOne d) := fun e =>
    mem_edge_box hd (abs_of_pos (zero_lt_one.trans_le (meshL_large hd))).le fun i => by simpa using mem_ball_iff.1 e.2 i
  choose Tl hTl hl using fun e : I => edge_prob hd hξ hX h1 (hI e) hε
  obtain ⟨M, hM⟩ := Finset.exists_le (Finset.univ.image Tl)
  refine ⟨max Ti M, hTi.trans_le (le_max_left _ _), fun S top k n => ⟨fun n' hn => ?_, hi _ (le_max_left _ _) S k _⟩⟩
  have he : n' - n ∈ I := mem_ball_iff.2 fun i => by simpa using abs_le_one_of_lAdj hn i
  exact hl ⟨n' - n, he⟩ _ ((hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans (le_max_right _ _)) S k _

/-- Local versions of the labels. -/
def verLab {Ω : Type} (Y : ℕ → Zd d → Space d → Ω → ℝ≥0∞) (T : ℝ) (top : ℕ) (ω : Ω) : LabelData d where
  dom := obox 0 18
  top := top
  level k n n' := Y k n (levVec n n') ω
  inter k n := Y k n (intVec d) ω
  thr _ := ENNReal.ofReal T

section Meas
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {R : ℝ} {Y : ℕ → Zd d → Space d → Ω → ℝ≥0∞} {T : ℝ} {top k : ℕ} {z : Zd d}

omit [NeZero d] mΩ in
theorem measurableSet_good' (hd : 3 ≤ d) {m : MeasurableSpace Ω} {j : ℕ} {n : Zd d} (hY : ∀ u ∈ obox (0 : Space d) (rOne d), Measurable[m] (Y j n u)) :
    MeasurableSet[m] {ω | n ∈ (verLab Y T top ω).good j} := by
  by_cases hz : vtx j n ∈ obox (0 : Space d) 18
  · have e : {ω | n ∈ (verLab Y T top ω).good j} = ⋂ n' : Zd d, ⋂ _ : LAdj n n', Y j n (levVec n n') ⁻¹' Iic (ENNReal.ofReal T) := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun h1 => h1 hz, fun h1 _ => h1⟩
    rw [e]
    exact MeasurableSet.iInter fun n' => MeasurableSet.iInter fun hn => hY _ (levVec_mem hd hn) measurableSet_Iic
  · have e : {ω | n ∈ (verLab Y T top ω).good j} = univ := eq_univ_of_forall fun ω h1 => absurd h1 hz
    rw [e]; exact MeasurableSet.univ

omit [NeZero d] mΩ in
theorem measurableSet_nice' (hd : 3 ≤ d) {m : MeasurableSpace Ω} (hY : ∀ u ∈ obox (0 : Space d) (rOne d), Measurable[m] (Y k z u))
    (hY' : ∀ n : Zd d, (∀ i, |n i - child z i| ≤ 2) → ∀ u ∈ obox (0 : Space d) (rOne d), Measurable[m] (Y (k + 1) n u)) :
    MeasurableSet[m] {ω | z ∈ (verLab Y T top ω).nice k} := by
  have e : {ω | z ∈ (verLab Y T top ω).nice k} = {ω | z ∈ (verLab Y T top ω).good k} ∩ {ω | k < top → ((vtx k z ∈ obox (0 : Space d) 18 → Y k z (intVec d) ω ≤
      ENNReal.ofReal T) ∧ ∀ n' : Zd d, (∀ i, |n' i - child z i| ≤ 2) → n' ∈ (verLab Y T top ω).good (k + 1))} := by
    ext ω
    refine and_congr Iff.rfl (forall_congr' fun _ => and_congr Iff.rfl ?_)
    exact forall_congr' fun n' => imp_congr (near_iff hd k n' (child z)) Iff.rfl
  rw [e]
  refine (measurableSet_good' hd hY).inter ?_
  by_cases hk : k < top
  · by_cases hz : vtx k z ∈ obox (0 : Space d) 18
    · have e2 : {ω | k < top → ((vtx k z ∈ obox (0 : Space d) 18 → Y k z (intVec d) ω ≤ ENNReal.ofReal T) ∧ ∀ n' : Zd d, (∀ i, |n' i - child z i| ≤ 2) →
          n' ∈ (verLab Y T top ω).good (k + 1))} = Y k z (intVec d) ⁻¹' Iic (ENNReal.ofReal T) ∩ ⋂ n' : Zd d, ⋂ _ : ∀ i, |n' i - child z i| ≤ 2,
          {ω | n' ∈ (verLab Y T top ω).good (k + 1)} := by
        ext ω; simp only [mem_ofPred_eq, hk, hz, forall_const, mem_inter_iff, mem_preimage, mem_Iic, mem_iInter]
      rw [e2]
      exact (hY _ (intVec_mem hd) measurableSet_Iic).inter (MeasurableSet.iInter fun n' => MeasurableSet.iInter fun hn => measurableSet_good' hd (hY' n' hn))
    · have e2 : {ω | k < top → ((vtx k z ∈ obox (0 : Space d) 18 → Y k z (intVec d) ω ≤ ENNReal.ofReal T) ∧ ∀ n' : Zd d, (∀ i, |n' i - child z i| ≤ 2) →
          n' ∈ (verLab Y T top ω).good (k + 1))} = ⋂ n' : Zd d, ⋂ _ : ∀ i, |n' i - child z i| ≤ 2, {ω | n' ∈ (verLab Y T top ω).good (k + 1)} := by
        ext ω; simp only [mem_ofPred_eq, hk, hz, forall_const, IsEmpty.forall_iff, true_and, mem_iInter]
      rw [e2]
      exact MeasurableSet.iInter fun n' => MeasurableSet.iInter fun hn => measurableSet_good' hd (hY' n' hn)
  · have e2 : {ω | k < top → ((vtx k z ∈ obox (0 : Space d) 18 → Y k z (intVec d) ω ≤ ENNReal.ofReal T) ∧ ∀ n' : Zd d, (∀ i, |n' i - child z i| ≤ 2) →
          n' ∈ (verLab Y T top ω).good (k + 1))} = univ := eq_univ_of_forall fun ω h => absurd h hk
    rw [e2]; exact MeasurableSet.univ

end Meas

/-- **The tail of `𝓡_k`** for the edges of the metric. -/
theorem tail_mesh (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (h1 : EdgeFinite K X) (h2 : EdgeLocal K ξ X) :
    ∃ T c C : ℝ, 0 < T ∧ 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
      P {ω | ¬ (meshLab ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) T (k + 1)).eventR k} ≤ ENNReal.ofReal (C * tl c k) := by
  classical
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  have hQ := qEdge_nonneg (d := d) hR0
  have hL := meshL_large hd
  have h24 := S04Edg.twentyFour_le hd
  have hdm : 0 ≤ Real.sqrt d * meshL d := by positivity
  have hq : 0 ≤ qLabel d R := by unfold qLabel; linarith
  obtain ⟨p₀, c, C, hp₀, -, hc, hC, hclu⟩ := finite_range_cluster_tail hd (2 * qLabel d R + 4) (by linarith)
  have hN0 : (0 : ℝ) < 3 ^ d + 1 + 5 ^ d * 3 ^ d := by positivity
  obtain ⟨T, hT, hprob⟩ := edges_prob hd hξ hX h1 (div_pos hp₀ hN0)
  set G := S06Mom.geo d 17 (by norm_num) with hG
  have hGd : G.dom = obox 0 18 := by change obox 0 ((17 : ℝ) + 1) = _; norm_num
  obtain ⟨N, hN⟩ := exists_geo_bound G
  obtain ⟨C', hC', habs⟩ := absorb (half_pos hc) (C := 2 * C * (2 * N + 5) ^ d) (q := d * Real.log 2) (by positivity)
    (mul_nonneg d.cast_nonneg (Real.log_nonneg one_le_two))
  refine ⟨T, c / 2 / 2, C', hT, by positivity, hC', fun {Ω _ P} S k => ?_⟩
  have := S.isProbabilityMeasure
  have hex : ∀ (j : ℕ) (n : Zd d) (u : Space d), ∃ Y : Ω → ℝ≥0∞, u ∈ obox (0 : Space d) (rOne d) →
      Measurable[noiseBlockSigma P S.W (noiseBox (obox (vtx j n) (rOne d * (2 : ℝ) ^ (-(j : ℝ)))) (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] Y ∧
        ∀ᵐ ω ∂P, edgeCost ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) j (vtx j n) u = Y ω := fun j n u => by
    by_cases hu : u ∈ obox (0 : Space d) (rOne d)
    · obtain ⟨Y, hY⟩ := h2 R hR u hu S j (vtx j n)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose Y hY using hex
  let L : Ω → LabelData d := fun ω => meshLab ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) T (k + 1)
  let L' : Ω → LabelData d := verLab Y T (k + 1)
  have hae : ∀ᵐ ω ∂P, (L ω).good = (L' ω).good ∧ (L ω).nice = (L' ω).nice := by
    have a1 : ∀ᵐ ω ∂P, ∀ (j : ℕ) (n n' : Zd d), LAdj n n' → (L ω).level j n n' = (L' ω).level j n n' :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun n' => by
        by_cases hn : LAdj n n'
        · filter_upwards [(hY j n _ (levVec_mem hd hn)).2] with ω h _ using h
        · exact ae_of_all _ fun _ h => absurd h hn
    have a2 : ∀ᵐ ω ∂P, ∀ (j : ℕ) (n : Zd d), (L ω).inter j n = (L' ω).inter j n :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun n => (hY j n _ (intVec_mem hd)).2
    filter_upwards [a1, a2] with ω b1 b2
    exact labels_congr rfl rfl rfl b1 b2
  have hs := scale_pos (-(k : ℝ))
  have m1 : ∀ z : Zd d, ∀ u ∈ obox (0 : Space d) (rOne d), Measurable[noiseBlockSigma P S.W (labReg R k z)] (Y k z u) := fun z u hu =>
    (hY k z u hu).1.mono (noiseBlockSigma_mono (edgeReg_sub le_rfl (a := 0) (by rw [sub_self, norm_zero])
      (by rw [zero_add]; exact mul_le_mul_of_nonneg_right (by unfold qLabel; linarith) hs.le))) le_rfl
  have m2 : ∀ z n : Zd d, (∀ i, |n i - child z i| ≤ 2) → ∀ u ∈ obox (0 : Space d) (rOne d), Measurable[noiseBlockSigma P S.W (labReg R k z)] (Y (k + 1) n u) :=
    fun z n hn u hu => (hY (k + 1) n u hu).1.mono (noiseBlockSigma_mono (edgeReg_sub (Nat.le_succ k) (norm_near hd k hn) (by
      have h1 : qEdge d R * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ qEdge d R * (2 : ℝ) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left (scale_le (by exact_mod_cast Nat.le_succ k)) hQ
      unfold qLabel; linarith))) le_rfl
  let Bg : Zd d → Set Ω := fun z => {ω | z ∉ (L' ω).good k}
  let Bn : Zd d → Set Ω := fun z => {ω | z ∉ (L' ω).nice k}
  have hg : ∀ z, MeasurableSet[noiseBlockSigma P S.W (labReg R k z)] (Bg z) := fun z => MeasurableSet.compl (measurableSet_good' hd (m1 z))
  have hn : ∀ z, MeasurableSet[noiseBlockSigma P S.W (labReg R k z)] (Bn z) := fun z => MeasurableSet.compl (measurableSet_nice' hd (m1 z) (m2 z))
  have key : ∀ B' : Zd d → Set Ω, (∀ z, MeasurableSet[noiseBlockSigma P S.W (labReg R k z)] (B' z)) → (∀ z, P (B' z) ≤ ENNReal.ofReal p₀) →
      P (largeBadComponent B' (bigBox d N k) (((k : ℝ) + 1) ^ 2)) ≤
        ENNReal.ofReal (C * (2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k) * Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))) := fun B' hm hp => by
    have h1 := hclu Ω P B' (fun z => wnsComplete_le _ P _ (hm z)) (finiteRange_reg S (disjoint_labReg hd R k) hm)
      (fun z => ENNReal.toReal_le_of_le_ofReal hp₀.le (hp z)) (bigBox d N k) (((k : ℝ) + 1) ^ 2) (by positivity)
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h1.trans ?_)
    have h2 : Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤ Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) :=
      (Real.exp_le_exp.2 (by have := k.cast_nonneg (α := ℝ); nlinarith)).trans (sq_tail_le hc k)
    exact mul_le_mul (by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_left (card_bigBox d N k) hC.le) h2 (Real.exp_pos _).le (by positivity)
  have hpr := fun z => label_prob' hd L (fun _ _ => rfl) (div_pos hp₀ hN0) (hprob S (k + 1)) k z
  rw [mul_div_cancel₀ _ hN0.ne'] at hpr
  have pg : ∀ z, P (Bg z) ≤ ENNReal.ofReal p₀ := fun z => (measure_mono_ae (by
    filter_upwards [hae] with ω e h
    rw [e.1]; exact h)).trans (hpr z).1
  have pn : ∀ z, P (Bn z) ≤ ENNReal.ofReal p₀ := fun z => (measure_mono_ae (by
    filter_upwards [hae] with ω e h
    rw [e.2]; exact h)).trans (hpr z).2
  have hsub : {ω | ¬ (L' ω).eventR k} ⊆ largeBadComponent Bg (bigBox d N k) (((k : ℝ) + 1) ^ 2) ∪ largeBadComponent Bn (bigBox d N k) (((k : ℝ) + 1) ^ 2) :=
    fun ω hω => by
    rcases not_and_or.1 (show ¬ (_ ∧ _) from hω) with h | h
    · exact Or.inl (mem_large (O := fun ω => (L' ω).good k) (fun _ _ => Iff.rfl) (fun ω z hz => bad_mem_bigBox hd (G := G) hGd.symm hN (Or.inl hz)) h)
    · exact Or.inr (mem_large (O := fun ω => (L' ω).nice k) (fun _ _ => Iff.rfl) (fun ω z hz => bad_mem_bigBox hd (G := G) hGd.symm hN (Or.inr hz)) h)
  have h0 : P {ω | ¬ (L ω).eventR k} ≤ P {ω | ¬ (L' ω).eventR k} := measure_mono_ae (by
    filter_upwards [hae] with ω e h
    unfold LabelData.eventR; rw [← e.1, ← e.2]; exact h)
  refine h0.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (key Bg hg pg) (key Bn hn pn)).trans ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (habs k))
  ring

/-- **Part 3.** -/
theorem meshTail (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (h1 : EdgeFinite K X) (h2 : EdgeLocal K ξ X) : MeshTail K ξ X := by
  intro P₀ _
  obtain ⟨T, c₁, C₁, hT, hc₁, hC₁, h₁⟩ := tail_mesh hd hξ hX h1 h2
  have hδ : 0 < Real.log 2 / (200 * ξ) := div_pos (Real.log_pos one_lt_two) (by positivity)
  set G := S06Mom.geo d 17 (by norm_num) with hG
  have hsub : ∀ x ∈ obox (0 : Space d) 18, x ∈ G.domPlus := fun x hx => dom_sub_domPlus G (by change x ∈ obox 0 ((17 : ℝ) + 1); norm_num; exact hx)
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := osc_tail K hδ G P₀
  obtain ⟨C₃, hC₃, h₃⟩ := Apx.sup_tail K
  obtain ⟨D₁, hD₁, u₁⟩ := Apx.union_tail hc₁ hC₁
  obtain ⟨D₂, hD₂, u₂⟩ := Apx.union_tail hc₂ hC₂
  obtain ⟨E₁, hE₁, t₁⟩ := Apx.tl_le_pow (half_pos hc₁) (zero_le_one (α := ℝ))
  obtain ⟨E₂, hE₂, t₂⟩ := Apx.tl_le_pow (half_pos hc₂) (zero_le_one (α := ℝ))
  refine ⟨T, C₃ * √1, hT, by simpa using hC₃, fun p hp => ?_⟩
  have ht : Tendsto (fun M : ℕ => (D₁ * E₁ + D₂ * E₂ + 4) * (2 : ℝ) ^ (-(1 * (M : ℝ)))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (D₁ * E₁ + D₂ * E₂ + 4)
    rw [mul_zero] at h1
    refine h1.congr fun M => ?_
    rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hp))
  refine ⟨max 1 M₀, fun {Ω _ P} S => ?_⟩
  set M := max 1 M₀ with hM
  have a1 := u₁ (P := P) (fun k ω => (meshLab ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) T (k + 1)).eventR k) M fun k _ => h₁ S k
  have a2 := u₂ (P := P) (fun k ω => ∀ x ∈ G.domPlus, ∀ y ∈ G.domPlus, (∀ i, |x i - y i| ≤ 16 * P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) →
    |S.H 0 k x ω - S.H 0 k y ω| ≤ Real.log 2 / (200 * ξ) * k) M fun k _ => h₂ S k
  have a3 := h₃ 1 le_rfl S M (le_max_left _ _)
  have hs := scale_pos (-(1 * (M : ℝ)))
  refine (measure_mono (t := _ ∪ (_ ∪ _)) fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add a1 ((measure_union_le _ _).trans (add_le_add a2 a3))).trans ?_))
  · by_contra hno
    rw [mem_union, mem_union, not_or, not_or] at hno
    refine hω ⟨not_not.1 hno.1, fun k hk x hx y hy => ?_, not_not.1 hno.2.2⟩
    exact (not_not.1 hno.2.1) k hk x (hsub x hx) y (hsub y hy)
  · rw [← ENNReal.ofReal_add (mul_nonneg hD₂.le (tl_pos _ _).le) (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg hD₁.le (tl_pos _ _).le) (add_nonneg (mul_nonneg hD₂.le (tl_pos _ _).le) (by positivity))]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hM₀ M (le_max_right _ _)).le)
    have b1 := mul_le_mul_of_nonneg_left (t₁ M) hD₁.le
    have b2 := mul_le_mul_of_nonneg_left (t₂ M) hD₂.le
    linarith

end AllChargeCovariance.Cer
