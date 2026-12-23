import NonposCharge.Proofs.S15AtoQua
import NonposCharge.Proofs.S15Sep
import NonposCharge.Proofs.S09Loc

/-!
# A crossing of minimal length is an arc and contains no sphere (Steps 1 and 2 of Lemma 15.19)

That an arc contains no sphere is proved without removing a point: a continuous real function on a sphere has equal values at two antipodal points (`d ≥ 2`), so it is not injective.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The crossing distance is the length of a path from `C_a` to `S_b`. -/
theorem exists_crossing_minimizer {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hT : crossT D a b < ∞) :
    ∃ (P : ℝ → Space d) (α β : ℝ), D.IsCurve P α β ∧ P α ∈ cbox (0 : Space d) a ∧ P β ∈ lsph (0 : Space d) b ∧ D.len P α β = crossT D a b := by
  have h1 : ∀ n : ℕ, ∃ p ∈ cbox (0 : Space d) a ×ˢ lsph (0 : Space d) b, intDist D (cbox 0 b) p.1 p.2 ≤ crossT D a b + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have h2 : crossT D a b < crossT D a b + ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.lt_add_right hT.ne (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h3 : (⨅ x ∈ cbox (0 : Space d) a, ⨅ y ∈ lsph (0 : Space d) b, D (x, y)) < crossT D a b + ENNReal.ofReal (1 / (n + 1 : ℝ)) := h2
    simp only [iInf_lt_iff] at h3
    obtain ⟨x, hx, y, hy, hxy⟩ := h3
    obtain ⟨P, α, β, hP, h4, h5, h6⟩ := exists_isCurve_len_lt hD.isLength hxy
    obtain ⟨s, t, hs, hst, ht, h7, h8, h9⟩ := exists_shell_piece_path hP.1 (isCurve_continuousOn hD hP) ha le_rfl hab le_rfl (h4 ▸ hx) (h5 ▸ hy)
    have hP' : D.IsCurve P s t := ⟨hst, hP.2.mono (Icc_subset_Icc hs ht)⟩
    refine ⟨(P s, P t), ⟨h7, h8⟩, ?_⟩
    exact (intDist_le_len hP' fun u hu => (mem_cbox_zero_iff (ha.trans hab).le).2 (h9 u hu).2).trans ((curveLength_mono (D.pt ∘ P) hs ht).trans h6.le)
  choose p hp hpT using h1
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := ((isCompact_cbox (0 : Space d) a).prod (isCompact_lsph (0 : Space d) b)).tendsto_subseq hp
  have hb : IsCompact (cbox (0 : Space d) b) := isCompact_cbox 0 b
  have h2 : intDist D (cbox 0 b) p₀.1 p₀.2 ≤ crossT D a b := by
    refine (intDist_le_liminf hD (G := fun _ => cbox (0 : Space d) b) (fun _ => hb) antitone_const (iInter_const _)
      (x := fun n => (p (φ n)).1) (y := fun n => (p (φ n)).2) ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim)).trans ?_
    have h3 : Tendsto (fun n : ℕ => crossT D a b + ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 (crossT D a b)) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.add h1
    rw [← (h3.comp hφ.tendsto_atTop).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => hpT (φ n))
  obtain ⟨P, α, β, hP, -, h4, h5, h6⟩ := exists_geodesic_compact hD hb (h2.trans_lt hT)
  refine ⟨P, α, β, hP, h4 ▸ hp₀.1, h5 ▸ hp₀.2, le_antisymm (h6.trans_le h2) ?_⟩
  exact (iInf₂_le_of_le (P α) (h4 ▸ hp₀.1) (iInf₂_le (P β) (h5 ▸ hp₀.2))).trans (D.le_len P hP.1)

/-- An arc contains no sphere. -/
theorem not_sphere_subset_arc (hd : 3 ≤ d) {Q : ℝ → Space d} {l : ℝ} (hQ : ContinuousOn Q (Icc 0 l)) (hinj : InjOn Q (Icc 0 l)) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ¬ Metric.sphere z r ⊆ Q '' Icc 0 l := by
  intro hsub
  have : Nontrivial (Space d) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
  set f : Space d → ℝ := Function.invFunOn Q (Icc 0 l) with hf
  have hfm : ∀ x ∈ Q '' Icc 0 l, f x ∈ Icc 0 l ∧ Q (f x) = x := fun x hx => ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hfc : ContinuousOn f (Q '' Icc 0 l) := by
    refine continuousOn_iff_isClosed.2 fun F hF => ⟨Q '' (Icc 0 l ∩ F),
      ((isCompact_Icc.inter_right hF).image_of_continuousOn (hQ.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨f x, ⟨(hfm x h2).1, h1⟩, (hfm x h2).2⟩, h2⟩
    · rintro ⟨⟨s, ⟨hs, hsF⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      rw [mem_preimage, hinj (hfm _ h2).1 hs (hfm _ h2).2]; exact hsF
  have hanti : ∀ x ∈ Metric.sphere z r, z + z - x ∈ Metric.sphere z r := fun x hx => by
    rw [mem_sphere_iff_norm] at hx ⊢
    rw [← hx, ← norm_neg (x - z)]; congr 1; abel
  have hg : ContinuousOn (fun x => f x - f (z + z - x)) (Metric.sphere z r) :=
    (hfc.mono hsub).sub ((hfc.mono hsub).comp (by fun_prop) hanti)
  have hrank : 1 < Module.rank ℝ (Space d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d)
  obtain ⟨x₀, hx₀⟩ := (NormedSpace.sphere_nonempty (x := z)).2 hr.le
  have hneg : ∀ x : Space d, z + z - (z + z - x) = x := fun x => by abel
  have h0 : ∃ x ∈ Metric.sphere z r, f x - f (z + z - x) = 0 := by
    rcases le_total (f x₀ - f (z + z - x₀)) 0 with h | h
    · exact (isPreconnected_sphere hrank z r).intermediate_value hx₀ (hanti _ hx₀) hg ⟨h, by simp only [hneg]; linarith⟩
    · exact (isPreconnected_sphere hrank z r).intermediate_value (hanti _ hx₀) hx₀ hg ⟨by simp only [hneg]; linarith, h⟩
  obtain ⟨x, hx, hx0⟩ := h0
  have h1 : x = z + z - x :=
    (hfm x (hsub hx)).2.symm.trans ((congrArg Q (sub_eq_zero.1 hx0)).trans (hfm _ (hsub (hanti x hx))).2)
  have h2 : x = z := by
    have h3 : (2 : ℝ) • x = (2 : ℝ) • z := by rw [two_smul, two_smul]; nth_rw 2 [h1]; abel
    exact smul_right_injective _ two_ne_zero h3
  rw [h2, Metric.mem_sphere, dist_self] at hx
  exact hr.ne hx

/-- A minimizer misses a point of every sphere. -/
theorem exists_notMem_minimizer (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {a b : ℝ} (hT : crossT D a b < ∞) {P : ℝ → Space d} {α β : ℝ}
    (hP : D.IsCurve P α β) (h0 : P α ∈ cbox (0 : Space d) a) (h1 : P β ∈ lsph (0 : Space d) b) (hL : D.len P α β = crossT D a b) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.sphere z r, w ∉ P '' Icc α β := by
  have hL' : D.len P α β ≠ ∞ := hL ▸ hT.ne
  obtain ⟨Q, σ, hQ, hσ, hσi, hPQ, hlen⟩ := exists_length_param D hP hL'
  set l := (D.len P α β).toReal with hl
  have hα : α ∈ Icc α β := left_mem_Icc.2 hP.1
  have hβ : β ∈ Icc α β := right_mem_Icc.2 hP.1
  have hσm : ∀ t ∈ Icc α β, σ t ∈ Icc 0 l := fun t ht => hσi ▸ mem_image_of_mem σ ht
  have e0 : σ α = 0 := by
    obtain ⟨t, ht, h⟩ : (0 : ℝ) ∈ σ '' Icc α β := by rw [hσi]; exact left_mem_Icc.2 ENNReal.toReal_nonneg
    exact le_antisymm ((hσ hα ht ht.1).trans h.le) (hσm α hα).1
  have e1 : σ β = l := by
    obtain ⟨t, ht, h⟩ : l ∈ σ '' Icc α β := by rw [hσi]; exact right_mem_Icc.2 ENNReal.toReal_nonneg
    exact le_antisymm (hσm β hβ).2 (h.ge.trans (hσ ht hβ ht.2))
  have q0 : Q 0 = P α := by rw [hPQ hα, Function.comp_apply, e0]
  have q1 : Q l = P β := by rw [hPQ hβ, Function.comp_apply, e1]
  have hTl : ENNReal.ofReal l ≤ D (Q 0, Q l) := by
    rw [q0, q1, hl, ENNReal.ofReal_toReal hL', hL]
    exact iInf₂_le_of_le (P α) h0 (iInf₂_le (P β) h1)
  have hne : ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, s < s' → Q s ≠ Q s' := fun s hs s' hs' hss h => by
    have h2 : D (Q 0, Q l) ≤ ENNReal.ofReal (s + (l - s')) := by
      calc D (Q 0, Q l) ≤ D (Q 0, Q s) + D (Q s, Q l) := D.triangle _ _ _
        _ ≤ D.len Q 0 s + D.len Q s' l := add_le_add (D.le_len Q hs.1) (by rw [h]; exact D.le_len Q hs'.2)
        _ = ENNReal.ofReal (s + (l - s')) := by
            rw [hlen 0 s le_rfl hs.1 hs.2, hlen s' l hs'.1 hs'.2 le_rfl, sub_zero, ← ENNReal.ofReal_add hs.1 (sub_nonneg.2 hs'.2)]
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by linarith [hs.1, hs'.2])).1 (hTl.trans h2)
    linarith
  have hinj : InjOn Q (Icc 0 l) := fun s hs s' hs' h => by
    rcases lt_trichotomy s s' with h2 | h2 | h2
    · exact (hne s hs s' hs' h2 h).elim
    · exact h2
    · exact (hne s' hs' s hs h2 h.symm).elim
  have himg : P '' Icc α β = Q '' Icc 0 l := by rw [← hσi, image_image]; exact image_congr hPQ
  have h2 := not_sphere_subset_arc hd (isCurve_continuousOn hD hQ) hinj z hr
  rw [himg]
  exact not_subset.1 h2

end NonposCharge.Proofs
