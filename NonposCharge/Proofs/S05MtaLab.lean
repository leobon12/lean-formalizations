import NonposCharge.Proofs.S05MtaInd
import NonposCharge.Proofs.S04Edg

/-!
# Lemma 5.5 (`lem:Mtail`): the labels good and nice

Locality: the labels at a vertex are determined by the noise and the uniform variables near this vertex. Probability: by Lemma 4.7 and Markov's inequality a vertex is not good or
not nice with a probability which is small for large `C₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge.Proofs.S05Mta

open S04Edg

variable {d : ℕ}

theorem abs_le_one_of_lAdj {n n' : Zd d} (h : LAdj n n') (i : Fin d) : |n' i - n i| ≤ 1 := by
  rw [abs_sub_comm]
  exact (Finset.single_le_sum (f := fun i => |n i - n' i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h.le

theorem meshL_large (hd : 3 ≤ d) : 1 ≤ meshL d := by
  have := twentyFour_le hd
  unfold meshL; linarith

theorem vtx_sub_apply (k : ℕ) (n n' : Zd d) (i : Fin d) : vtx k n i - vtx k n' i = meshL d * (2 : ℝ) ^ (-(k : ℝ)) * ((n i : ℝ) - n' i) := by
  rw [vtx, vtx, HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply]; ring

theorem two_rpow_succ (k : ℕ) : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
  rw [← Real.rpow_sub_one two_ne_zero]; congr 1; push_cast; ring

/-- The vertices `z'` in the definition of a nice vertex. -/
theorem near_iff (hd : 3 ≤ d) (k : ℕ) (n' c : Zd d) :
    (∀ i, |vtx (k + 1) n' i - vtx (k + 1) c i| ≤ meshL d * (2 : ℝ) ^ (-(k : ℝ))) ↔ ∀ i, |n' i - c i| ≤ 2 := by
  have hL := meshL_large hd
  have hs := scale_pos (-(k : ℝ))
  have h0 : 0 < meshL d * (2 : ℝ) ^ (-(k : ℝ)) := by positivity
  refine forall_congr' fun i => ?_
  rw [vtx_sub_apply, two_rpow_succ, abs_mul, abs_of_pos (by positivity)]
  have e : meshL d * ((2 : ℝ) ^ (-(k : ℝ)) / 2) * |(n' i : ℝ) - c i| = meshL d * (2 : ℝ) ^ (-(k : ℝ)) * (|(n' i : ℝ) - c i| / 2) := by ring
  rw [e, mul_le_iff_le_one_right h0, div_le_one two_pos]
  exact_mod_cast Iff.rfl

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ : ℝ}

/-- The radius `√d R₁ + R_K` of the noise which determines an edge, in units of `2^{-k}`. -/
def qRad (d : ℕ) (R : ℝ) : ℝ := Real.sqrt d * rOne d + R

/-- The noise which determines the edges of level `k` at the vertex `n`. -/
def edgeBox (R : ℝ) (t : ℝ≥0) (k : ℕ) (n : Zd d) : Set (ℝ × Space d) :=
  noiseBox {vtx k n} (qRad d R * (2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(k : ℝ)))

omit [NeZero d] in
theorem rOne_pos (hd : 3 ≤ d) : 0 < rOne d := by linarith [rOne_large hd, twentyFour_le hd]

theorem measurable_level (hd : 3 ≤ d) (hξ : 0 < ξ) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) {t : ℝ≥0} {k : ℕ} (hkt : (k : ℝ≥0) ≤ t)
    {n n' : Zd d} (hn : LAdj n n') {E : Set (ℝ × Space d)} {J : Set (ℕ × Zd d)} (hE : edgeBox R t k n ⊆ E) (h1 : (k, n) ∈ J) (h2 : (k, n') ∈ J) :
    Measurable[locSig X E J] (X.levelCost t k n n') := by
  have hr := scale_pos (-(k : ℝ))
  have hself : meshBall k n ⊆ cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ))) :=
    meshBall_sub hd le_rfl (by rw [sub_self, norm_zero]; have := twentyFour_le hd; positivity)
  exact (measurable_edge hd hξ X hR le_rfl hkt n n' (mul_pos (rOne_pos hd) hr) hself (meshBall_sub hd le_rfl (norm_vtx_level hd k hn).le)
    (q := qRad d R * (2 : ℝ) ^ (-(k : ℝ))) (le_of_eq (by rw [qRad]; ring))).mono
    (sup_le (sup_le ((noiseBlockSigma_mono hE).trans le_sup_left) ((unif_le X h1).trans le_sup_right)) ((unif_le X h2).trans le_sup_right)) le_rfl

theorem measurable_inter (hd : 3 ≤ d) (hξ : 0 < ξ) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) {t : ℝ≥0} {k : ℕ} (hkt : ((k + 1 : ℕ) : ℝ≥0) ≤ t)
    {n : Zd d} {E : Set (ℝ × Space d)} {J : Set (ℕ × Zd d)} (hE : edgeBox R t k n ⊆ E) (h1 : (k, n) ∈ J) (h2 : (k + 1, child n) ∈ J) :
    Measurable[locSig X E J] (X.interCost t k n) := by
  have hr := scale_pos (-(k : ℝ))
  have h24 := twentyFour_le hd
  have hself : meshBall k n ⊆ cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ))) :=
    meshBall_sub hd le_rfl (by rw [sub_self, norm_zero]; positivity)
  have hN' : ‖vtx (k + 1) (child n) - vtx k n‖ ≤ 4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) := by rw [norm_vtx_child hd k n]; gcongr; norm_num
  exact (measurable_edge hd hξ X hR (Nat.le_succ k) hkt n (child n) (mul_pos (rOne_pos hd) hr) hself (meshBall_sub hd (Nat.le_succ k) hN')
    (q := qRad d R * (2 : ℝ) ^ (-(k : ℝ))) (le_of_eq (by rw [qRad]; ring))).mono
    (sup_le (sup_le ((noiseBlockSigma_mono hE).trans le_sup_left) ((unif_le X h1).trans le_sup_right)) ((unif_le X h2).trans le_sup_right)) le_rfl

/-- `E` and `J` contain what determines the label good of level `k` at `n`. -/
def Covers (D : DepthParam d) (R : ℝ) (t : ℝ≥0) (E : Set (ℝ × Space d)) (J : Set (ℕ × Zd d)) (k : ℕ) (n : Zd d) : Prop :=
  vtx k n ∈ D.geo.dom → edgeBox R t k n ⊆ E ∧ ∀ n' : Zd d, (∀ i, |n' i - n i| ≤ 1) → (k, n') ∈ J

theorem measurableSet_good (hd : 3 ≤ d) (hξ : 0 < ξ) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) (D : DepthParam d) {t : ℝ≥0} {k : ℕ}
    (hkt : (k : ℝ≥0) ≤ t) {n : Zd d} {E : Set (ℝ × Space d)} {J : Set (ℕ × Zd d)} (h : Covers D R t E J k n) :
    MeasurableSet[locSig X E J] {ω | n ∈ (X.labels D t ω).good k} := by
  by_cases hz : vtx k n ∈ D.geo.dom
  · obtain ⟨hE, hJ⟩ := h hz
    have e : {ω | n ∈ (X.labels D t ω).good k} = ⋂ n' : Zd d, ⋂ _ : LAdj n n', X.levelCost t k n n' ⁻¹' Iic ((ENNReal.ofReal (D.C₀ * (2 : ℝ) ^ (-(k : ℝ)) * D.B (t - k)))) := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun h1 => h1 hz, fun h1 _ => h1⟩
    rw [e]
    exact @MeasurableSet.iInter _ _ (locSig X E J) _ _ fun n' => @MeasurableSet.iInter _ _ (locSig X E J) _ _ fun hn =>
      measurable_level hd hξ X hR hkt hn hE (hJ n fun i => by simp) (hJ n' (abs_le_one_of_lAdj hn)) measurableSet_Iic
  · have e : {ω | n ∈ (X.labels D t ω).good k} = univ := eq_univ_of_forall fun ω h1 => absurd h1 hz
    rw [e]
    exact @MeasurableSet.univ _ (locSig X E J)

theorem measurableSet_nice (hd : 3 ≤ d) (hξ : 0 < ξ) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) (D : DepthParam d) {t : ℝ≥0} {k : ℕ}
    (hkt : (k : ℝ≥0) ≤ t) {n : Zd d} {E : Set (ℝ × Space d)} {J : Set (ℕ × Zd d)} (h : Covers D R t E J k n) (h1 : vtx k n ∈ D.geo.dom → (k + 1, child n) ∈ J)
    (h2 : k < ⌊t⌋₊ → ∀ n' : Zd d, (∀ i, |n' i - child n i| ≤ 2) → Covers D R t E J (k + 1) n') :
    MeasurableSet[locSig X E J] {ω | n ∈ (X.labels D t ω).nice k} := by
  have hg := measurableSet_good hd hξ X hR D hkt h
  by_cases hk : k < ⌊t⌋₊
  · have hkt' : ((k + 1 : ℕ) : ℝ≥0) ≤ t := (Nat.le_floor_iff t.2).1 hk
    have e : {ω | n ∈ (X.labels D t ω).nice k} = {ω | n ∈ (X.labels D t ω).good k} ∩ ({ω | vtx k n ∈ D.geo.dom → X.interCost t k n ω ≤
        ENNReal.ofReal (D.C₀ * (2 : ℝ) ^ (-(k : ℝ)) * D.B (t - k))} ∩ ⋂ n' : Zd d, ⋂ _ : ∀ i, |n' i - child n i| ≤ 2, {ω | n' ∈ (X.labels D t ω).good (k + 1)}) := by
      ext ω
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      refine and_congr Iff.rfl ((forall_prop_of_true (show k < (X.labels D t ω).top from hk)).trans (and_congr Iff.rfl ?_))
      exact forall_congr' fun n' => imp_congr (near_iff hd k n' (child n)) Iff.rfl
    rw [e]
    refine hg.inter (MeasurableSet.inter ?_ ?_)
    · by_cases hz : vtx k n ∈ D.geo.dom
      · have e2 : {ω | vtx k n ∈ D.geo.dom → X.interCost t k n ω ≤ ENNReal.ofReal (D.C₀ * (2 : ℝ) ^ (-(k : ℝ)) * D.B (t - k))} =
            X.interCost t k n ⁻¹' Iic (ENNReal.ofReal (D.C₀ * (2 : ℝ) ^ (-(k : ℝ)) * D.B (t - k))) := by
          ext ω; exact forall_prop_of_true hz
        rw [e2]
        exact measurable_inter hd hξ X hR hkt' (h hz).1 ((h hz).2 n fun i => by simp) (h1 hz) measurableSet_Iic
      · have e2 : {ω | vtx k n ∈ D.geo.dom → X.interCost t k n ω ≤ ENNReal.ofReal (D.C₀ * (2 : ℝ) ^ (-(k : ℝ)) * D.B (t - k))} = univ :=
          eq_univ_of_forall fun ω hz' => absurd hz' hz
        rw [e2]
        exact @MeasurableSet.univ _ (locSig X E J)
    · exact @MeasurableSet.iInter _ _ (locSig X E J) _ _ fun n' => @MeasurableSet.iInter _ _ (locSig X E J) _ _ fun hn =>
        measurableSet_good hd hξ X hR D hkt' (h2 hk n' hn)
  · have e : {ω | n ∈ (X.labels D t ω).nice k} = {ω | n ∈ (X.labels D t ω).good k} := by
      ext ω
      exact and_iff_left fun h3 => absurd h3 hk
    rw [e]
    exact hg

/-! ### Probability -/

omit [NeZero d] in
/-- Markov's inequality for `‖Y‖_r ≤ a`. -/
theorem markov {Y : Ω → ℝ≥0∞} (hY : Measurable Y) {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b) (h : momNorm P r Y ≤ ENNReal.ofReal a) :
    P {ω | ¬ Y ω ≤ ENNReal.ofReal b} ≤ ENNReal.ofReal ((a / b) ^ r) := by
  have h1 : ∫⁻ ω, Y ω ^ r ∂P ≤ ENNReal.ofReal (a ^ r) := by
    have h2 := ENNReal.rpow_le_rpow h hr.le
    rwa [momNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg ha hr.le] at h2
  have hbr : 0 < b ^ r := Real.rpow_pos_of_pos hb r
  have h3 := meas_ge_le_lintegral_div (μ := P) (hY.pow_const r).aemeasurable (ENNReal.ofReal_pos.2 hbr).ne' ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω => ?_).trans (h3.trans ?_)
  · change ENNReal.ofReal (b ^ r) ≤ Y ω ^ r
    rw [← ENNReal.ofReal_rpow_of_pos hb]
    exact ENNReal.rpow_le_rpow (not_le.1 hω).le hr.le
  · rw [Real.div_rpow ha hb.le, ENNReal.ofReal_div_of_pos hbr]
    exact ENNReal.div_le_div_right h1 _

theorem sub_mem_index {Θ : Set ℝ≥0} (h : Θ = range ((↑) : ℕ → ℝ≥0) ∨ Θ = univ) {t : ℝ≥0} (ht : t ∈ Θ) (k : ℕ) : t - k ∈ Θ := by
  rcases h with h | h
  · rw [h] at ht ⊢
    obtain ⟨n, rfl⟩ := ht
    exact ⟨n - k, Nat.cast_tsub n k⟩
  · rw [h]; exact mem_univ _

/-- An edge has a large cost with small probability. -/
theorem edge_prob (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) {Θ : Set ℝ≥0} {K₀ : ℝ}
      {B : ℝ≥0 → ℝ}, IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ (k : ℕ) (n : Zd d),
        (∀ n', LAdj n n' → (k : ℝ≥0) ≤ t → P {ω | ¬ X.levelCost t k n n' ω ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k))} ≤ ENNReal.ofReal δ) ∧
        ((k : ℝ≥0) + 1 ≤ t → P {ω | ¬ X.interCost t k n ω ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k))} ≤ ENNReal.ofReal δ) := by
  obtain ⟨C, hC, h⟩ := edge_moments hd K hξ hq
  have hp := half_pos (pPar_pos hξ)
  have hδ' : 0 < δ ^ (pPar ξ / 2)⁻¹ := Real.rpow_pos_of_pos hδ _
  refine ⟨C / δ ^ (pPar ξ / 2)⁻¹, by positivity, fun C₀ hC₀ {Ω _ P S} X {Θ K₀ B} hB t ht k n => ?_⟩
  have hC0 : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀
  have hm := sub_mem_index hB.index ht k
  have hBp := hB.pos _ hm
  have hs := scale_pos (-(k : ℝ))
  have key : ∀ {Y : Ω → ℝ≥0∞}, Measurable Y → momNorm P (pPar ξ / 2) Y ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(k : ℝ))) * S.A ξ (t - k) →
      P {ω | ¬ Y ω ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k))} ≤ ENNReal.ofReal δ := fun {Y} hY hmom => by
    have h1 := hmom.trans (mul_le_mul' le_rfl (hB.A_le _ hm))
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    refine (markov hY hp (by positivity) (by positivity) h1).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : C * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k) / (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k)) = C / C₀ := by field_simp
    have h2 : C / C₀ ≤ δ ^ (pPar ξ / 2)⁻¹ := by
      rw [div_le_iff₀ hC0]
      rwa [div_le_iff₀ hδ', mul_comm] at hC₀
    rw [e]
    calc (C / C₀) ^ (pPar ξ / 2) ≤ (δ ^ (pPar ξ / 2)⁻¹) ^ (pPar ξ / 2) := Real.rpow_le_rpow (by positivity) h2 hp.le
      _ = δ := by rw [← Real.rpow_mul hδ.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hle : ∀ (E : Set (ℝ × Space d)) (k' : ℕ) (n n' : Zd d), noiseBlockSigma P S.W E ⊔ MeasurableSpace.comap (X.unif k n) inferInstance ⊔
      MeasurableSpace.comap (X.unif k' n') inferInstance ≤ ‹MeasurableSpace Ω› := fun E k' n n' =>
    sup_le (sup_le (wnsComplete_le _ P) (X.measurable_unif k n).comap_le) (X.measurable_unif k' n').comap_le
  obtain ⟨h1, h2⟩ := h X t k n
  exact ⟨fun n' hn hk => key ((h1 n' hn hk).2.mono (hle _ _ _ _) le_rfl) (h1 n' hn hk).1, fun hk => key ((h2 hk).2.mono (hle _ _ _ _) le_rfl) (h2 hk).1⟩

omit [NeZero d] in
theorem card_ball (c : Zd d) (r : ℕ) : (Finset.Icc (fun i => c i - (r : ℤ)) (fun i => c i + r)).card = (2 * r + 1) ^ d := by
  rw [Pi.card_Icc]
  simp only [Int.card_Icc]
  have h : ∀ i, (c i + (r : ℤ) + 1 - (c i - r)).toNat = 2 * r + 1 := fun i => by omega
  simp only [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [NeZero d] in
theorem mem_ball_iff {c n : Zd d} {r : ℕ} : n ∈ Finset.Icc (fun i => c i - (r : ℤ)) (fun i => c i + r) ↔ ∀ i, |n i - c i| ≤ r := by
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Both kinds of bad labels have small probability. -/
theorem label_prob (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ → ∀ (G : Geometry d) (P₀ : Polynomial ℝ) (m₀ : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
      (X : MeshPoints S ξ) {Θ : Set ℝ≥0} {K₀ : ℝ} {B : ℝ≥0 → ℝ}, IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ k : ℕ, (k : ℝ≥0) ≤ t → ∀ n : Zd d,
        P {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).good k} ≤ ENNReal.ofReal δ ∧ P {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).nice k} ≤ ENNReal.ofReal δ := by
  classical
  set N : ℝ := 3 ^ d + 1 + 5 ^ d * 3 ^ d with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨C₁, hC₁, h⟩ := edge_prob hd K hξ hq (div_pos hδ hN0)
  refine ⟨C₁, hC₁, fun C₀ hC₀ G P₀ m₀ {Ω _ P S} X {Θ K₀ B} hB t ht => ?_⟩
  have h' := h C₀ hC₀ X hB t ht
  set η := δ / N with hη
  have hη0 : 0 < η := div_pos hδ hN0
  have hgood : ∀ k : ℕ, (k : ℝ≥0) ≤ t → ∀ n : Zd d, P {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).good k} ≤ ENNReal.ofReal (3 ^ d * η) := fun k hk n => by
    have hsub : {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).good k} ⊆ ⋃ n' ∈ (Finset.Icc (fun i => n i - ((1 : ℕ) : ℤ)) (fun i => n i + ((1 : ℕ) : ℤ))).filter (LAdj n),
        {ω | ¬ X.levelCost t k n n' ω ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k))} := fun ω hω => by
      have h1 : ¬ (vtx k n ∈ G.dom → ∀ n', LAdj n n' → X.levelCost t k n n' ω ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k))) := hω
      push Not at h1
      obtain ⟨-, n', hn, hlt⟩ := h1
      exact mem_iUnion₂.2 ⟨n', Finset.mem_filter.2 ⟨mem_ball_iff.2 fun i => by simpa using abs_le_one_of_lAdj hn i, hn⟩, not_le.2 hlt⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n' hn' => (h' k n).1 n' (Finset.mem_filter.1 hn').2 hk).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ le_rfl
    have h2 := (Finset.card_filter_le (Finset.Icc (fun i => n i - ((1 : ℕ) : ℤ)) (fun i => n i + ((1 : ℕ) : ℤ))) (LAdj n)).trans_eq (card_ball n 1)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h2)
  have hδη : δ = N * η := by rw [hη]; field_simp
  intro k hk n
  refine ⟨(hgood k hk n).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · rw [hδη, hN]
    have : 0 ≤ (1 + 5 ^ d * 3 ^ d) * η := by positivity
    linarith
  by_cases hkt : k < ⌊t⌋₊
  · have hkt' : ((k + 1 : ℕ) : ℝ≥0) ≤ t := (Nat.le_floor_iff t.2).1 hkt
    have hsub : {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).nice k} ⊆ ({ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).good k} ∪
        {ω | ¬ X.interCost t k n ω ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(k : ℝ)) * B (t - k))}) ∪
        ⋃ n' ∈ Finset.Icc (fun i => child n i - ((2 : ℕ) : ℤ)) (fun i => child n i + ((2 : ℕ) : ℤ)), {ω | n' ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).good (k + 1)} := fun ω hω => by
      by_contra hcon
      simp only [mem_union, not_or, mem_iUnion₂, not_exists, mem_ofPred_eq, not_not] at hcon
      refine hω ⟨hcon.1.1, fun _ => ⟨fun _ => hcon.1.2, fun n' hn' => hcon.2 n' (mem_ball_iff.2 fun i => ?_)⟩⟩
      exact_mod_cast (near_iff hd k n' (child n)).1 hn' i
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (hgood k hk n)
      ((h' k n).2 (by exact_mod_cast hkt')))) ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n' _ => hgood (k + 1) hkt' n'))).trans ?_))
    rw [Finset.sum_const, card_ball, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) hη0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hδη, hN]; push_cast; ring
  · have e : {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).nice k} ⊆ {ω | n ∉ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).good k} := fun ω hω hg =>
      hω ⟨hg, fun h3 => absurd h3 hkt⟩
    refine (measure_mono e).trans ((hgood k hk n).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hδη, hN]
    have : 0 ≤ (1 + 5 ^ d * 3 ^ d) * η := by positivity
    linarith

end NonposCharge.Proofs.S05Mta
