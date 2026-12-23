import NonposCharge.Defs.S16
import NonposCharge.Proofs.S15Sep

/-!
# Lemma 16.10 (`lem:properdet`): completeness and geodesics

(a) The whole space is complete for `D`: a `D`-Cauchy sequence is bounded, so it has a Euclidean limit point, which is its `D`-limit by lower semicontinuity. The set of nonsingular points is `D`-closed, because singular points are
isolated. (b) Limit of paths of almost minimal length, by Lemma 9.2(b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem isClosed_nonsing (D : ExtMetric (Space d)) : IsClosed (D.pt '' nonsing D) := by
  rw [← isOpen_compl_iff, EMetric.isOpen_iff]
  intro x hx
  have hs : IsSingular D (D.val x) := by
    by_contra h
    exact hx ⟨D.val x, h, rfl⟩
  refine ⟨1, one_pos, fun y hy => ?_⟩
  have hyx : D (D.val y, D.val x) < 1 := hy
  have h1 : D.val y = D.val x := by
    by_contra hne
    rw [D.comm, hs _ hne] at hyx
    exact absurd hyx (not_lt.2 le_top)
  have h2 : y = x := h1
  exact h2 ▸ hx

theorem complete_of_lsc {D : ExtMetric (Space d)} (hlsc : LowerSemicontinuous fun p : Space d × Space d => D p)
    (hb : BoundedSetsBounded D) (u : ℕ → Space d) (hu : CauchySeq (D.pt ∘ u)) : ∃ x, Tendsto (D.pt ∘ u) atTop (𝓝 (D.pt x)) := by
  have hC : ∀ e : ℝ≥0∞, 0 < e → ∃ N, ∀ m, N ≤ m → ∀ n, N ≤ n → D (u m, u n) < e := EMetric.cauchySeq_iff.1 hu
  obtain ⟨N, hN⟩ := hC 1 one_pos
  have hbd : Bornology.IsBounded (u '' Ici N) := hb _ ⟨1, by
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    exact (hN m hm n hn).le⟩
  obtain ⟨x, -, φ, hφ, hx⟩ := tendsto_subseq_of_bounded hbd (x := fun n => u (N + n)) fun n => mem_image_of_mem u (Nat.le_add_right N n)
  refine ⟨x, EMetric.tendsto_atTop.2 fun e he => ?_⟩
  obtain ⟨e', he', hee⟩ := exists_between he
  obtain ⟨M, hM⟩ := hC e' he'
  refine ⟨M, fun m hm => lt_of_le_of_lt ?_ hee⟩
  have hcl : IsClosed {p : Space d × Space d | D p ≤ e'} := hlsc.isClosed_preimage e'
  have hlim : Tendsto (fun n => (u m, u (N + φ n))) atTop (𝓝 (u m, x)) := tendsto_const_nhds.prodMk_nhds hx
  refine hcl.mem_of_tendsto hlim ((eventually_ge_atTop M).mono fun n hn => ?_)
  exact (hM m hm _ (hn.trans ((hφ.id_le n).trans (Nat.le_add_left _ _)))).le

/-- A `D`-path of almost minimal length, parametrized by length. -/
theorem exists_almost_geodesic {D : ExtMetric (Space d)} (hD : D.IsLength) {x y : Space d} (h : D (x, y) < ∞) {e : ℝ} (he : 0 < e) :
    ∃ (l : ℝ) (Q : ℝ → Space d), (D (x, y)).toReal ≤ l ∧ l ≤ (D (x, y)).toReal + e ∧ Q 0 = x ∧ Q l = y ∧
      ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, D (Q s, Q s') ≤ ENNReal.ofReal |s - s'| := by
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := exists_isCurve_len_lt hD (ENNReal.lt_add_right h.ne (ENNReal.ofReal_pos.2 he).ne')
  obtain ⟨Q, σ, hQ, hσ, him, hPQ, hlen⟩ := exists_length_param D hP hl.ne_top
  have hL := hQ.1
  have haI : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hP.1
  have h0 : σ a = 0 := by
    obtain ⟨u, hu, hu0⟩ : (0 : ℝ) ∈ σ '' Icc a b := him ▸ left_mem_Icc.2 hL
    exact le_antisymm (hu0 ▸ hσ haI hu hu.1) (him ▸ mem_image_of_mem σ haI : σ a ∈ Icc 0 _).1
  have h1 : σ b = (D.len P a b).toReal := by
    obtain ⟨u, hu, hu0⟩ : (D.len P a b).toReal ∈ σ '' Icc a b := him ▸ right_mem_Icc.2 hL
    exact le_antisymm (him ▸ mem_image_of_mem σ hbI : σ b ∈ Icc 0 _).2 (hu0 ▸ hσ hu hbI hu.2)
  refine ⟨(D.len P a b).toReal, Q, ?_, ?_, ?_, ?_, ?_⟩
  · refine ENNReal.toReal_mono hl.ne_top ?_
    have h2 := D.le_len P hP.1
    rwa [ha, hb] at h2
  · refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h.ne, ENNReal.ofReal_ne_top⟩) hl.le).trans_eq ?_
    rw [ENNReal.toReal_add h.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he.le]
  · rw [← h0, ← ha]; exact (hPQ haI).symm
  · rw [← h1, ← hb]; exact (hPQ hbI).symm
  · have key : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ (D.len P a b).toReal → D (Q s, Q s') ≤ ENNReal.ofReal (s' - s) := fun s s' hs hss hs' =>
      (D.le_len Q hss).trans (hlen s s' hs hss hs').le
    intro s hs s' hs'
    rcases le_total s s' with hss | hss
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss)]; exact key s s' hs.1 hss hs'.2
    · rw [D.comm, abs_of_nonneg (sub_nonneg.2 hss)]; exact key s' s hs'.1 hss hs.2

theorem geodesic_of_lsc {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hb : BoundedSetsBounded D) : FinitePairsGeodesic D := by
  intro x y hxy
  set l₀ := (D (x, y)).toReal with hl₀
  have hl0 : 0 ≤ l₀ := ENNReal.toReal_nonneg
  have hD0 : D (x, y) = ENNReal.ofReal l₀ := (ENNReal.ofReal_toReal hxy.ne).symm
  choose l Q hl1 hl2 hQ0 hQl hQ using fun n : ℕ => exists_almost_geodesic hD.isLength hxy (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hlim : Tendsto l atTop (𝓝 l₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hl1 hl2
    simpa using (tendsto_const_nhds (x := l₀)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hln : ∀ n, 0 ≤ l n := fun n => hl0.trans (hl1 n)
  -- all paths are in one compact set
  let A : Set (Space d) := {z | D (x, z) ≤ ENNReal.ofReal (l₀ + 1)}
  have hA : Bornology.IsBounded A := hb _ ⟨Real.toNNReal (l₀ + 1) + Real.toNNReal (l₀ + 1), fun z hz z' hz' => by
    refine (D.triangle z x z').trans ?_
    rw [D.comm z x, ENNReal.coe_add]
    exact add_le_add hz hz'⟩
  have hmaps : ∀ n, MapsTo (Q n) (Icc 0 (l n)) (closure A) := fun n s hs => subset_closure (by
    have h1 := hQ n 0 (left_mem_Icc.2 (hln n)) s hs
    rw [hQ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    linarith [hs.2, hl2 n])
  obtain ⟨φ, γ, -, hunif, hlip, hend, -⟩ := limit_paths hD hA.isCompact_closure Q l l₀ hln hmaps hQ hlim
  have h0I : (0 : ℝ) ∈ Icc 0 l₀ := left_mem_Icc.2 hl0
  have h1I : l₀ ∈ Icc 0 l₀ := right_mem_Icc.2 hl0
  have hγ0 : γ 0 = x := by
    refine tendsto_nhds_unique (hunif.tendsto_at h0I) ?_
    simp only [min_eq_left (hln _), hQ0]
    exact tendsto_const_nhds
  have hγ1 : γ l₀ = y := by
    simp only [hQl] at hend
    exact (tendsto_nhds_unique hend tendsto_const_nhds)
  have key : ∀ s ∈ Icc 0 l₀, ∀ t ∈ Icc 0 l₀, s ≤ t → D (γ s, γ t) = ENNReal.ofReal |s - t| := by
    intro s hs t ht hst
    refine le_antisymm (hlip s hs t ht) ?_
    have h1 := hlip 0 h0I s hs
    have h2 := hlip t ht l₀ h1I
    have h3 := hlip s hs t ht
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h1
    rw [hγ1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h2
    have h4 : D (x, y) ≤ ENNReal.ofReal s + (D (γ s, γ t) + ENNReal.ofReal (l₀ - t)) :=
      (D.triangle x (γ s) y).trans (add_le_add h1 ((D.triangle _ (γ t) _).trans (add_le_add_right h2 _)))
    have h5 : D (γ s, γ t) = ENNReal.ofReal (D (γ s, γ t)).toReal := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)).symm
    have ht2 := sub_nonneg.2 ht.2
    rw [hD0, h5, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ht2, ← ENNReal.ofReal_add hs.1 (add_nonneg ENNReal.toReal_nonneg ht2),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hs.1 (add_nonneg ENNReal.toReal_nonneg ht2))] at h4
    rw [h5, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨γ, hγ0, hγ1, hD.continuous_val.comp_continuousOn (lip_iff.2 hlip).continuousOn, fun s hs t ht => ?_⟩
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [D.comm, abs_sub_comm]; exact key t ht s hs h

set_option linter.unusedVariables false in
/-- **Lemma 16.10** (`lem:properdet`), completeness and geodesics. The assumption `3 ≤ d` is not used. -/
theorem complete_geodesic (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hlsc : LowerSemicontinuous fun p : Space d × Space d => D p)
    (hb : BoundedSetsBounded D) : ComponentComplete D ∧ FinitePairsGeodesic D := by
  refine ⟨?_, geodesic_of_lsc hD hb⟩
  have : CompleteSpace D.Space := EMetric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨x, hx⟩ := complete_of_lsc hlsc hb (D.val ∘ u) hu
    exact ⟨D.pt x, hx⟩
  exact (isClosed_nonsing D).isComplete

end NonposCharge.Proofs
