import NonposCharge.Defs.S15
import NonposCharge.Proofs.S15EpiCross
import NonposCharge.Proofs.S09LocPath

/-!
# Lemma 15.16 (`lem:epidist`): distances of sets under epigraph convergence

(b) and (c) have a common proof, `tendsto_setDist_of_approx`: `A`, `B` are compact, `U`, `V` are open, the points of `A` and `B` can be approximated for `D` from `U` and `V`,
and `F n ≤ D_n(x,y)` on `U × V`. For (b) `F n = D_n(A,B)`; for (c) this is `eq:crossball` with `V` the complement of `C_b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- (a) -/
theorem setDist_le_liminf {Dn : ℕ → LSC d} {D : LSC d} (h : Tendsto Dn atTop (𝓝 D)) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) :
    setDist D A B ≤ liminf (fun n => setDist (Dn n) A B) atTop := by
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · simp [setDist]
  rcases B.eq_empty_or_nonempty with rfl | hB'
  · simp [setDist]
  by_contra hlt
  obtain ⟨r, h1, h2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) h1)
  have h3 : ∀ n, ∃ p ∈ A ×ˢ B, Dn (φ n) p ≤ r := fun n => by
    obtain ⟨x, hx, y, hy, he⟩ := exists_setDist_eq (Dn (φ n)).2 hA hB hA' hB'
    exact ⟨(x, y), ⟨hx, hy⟩, he ▸ (hφr n).le⟩
  choose p hp hpr using h3
  obtain ⟨p₀, hp₀, ψ, hψ, hpψ⟩ := (hA.prod hB).tendsto_subseq hp
  have h4 := ((lsc_tendsto_iff (fun n => Dn (φ (ψ n))) D).1 (h.comp (hφ.comp hψ).tendsto_atTop)).1 (fun n => p (ψ n)) p₀ hpψ
  have h5 : liminf (fun n => Dn (φ (ψ n)) (p (ψ n))) atTop ≤ r :=
    (liminf_le_liminf (Eventually.of_forall fun n => hpr (ψ n))).trans_eq (by simp)
  refine absurd h2 (not_lt.2 ?_)
  rw [setDist_eq_iInf_prod]
  exact (iInf₂_le p₀ hp₀).trans (h4.trans h5)

/-- An upper bound which holds near `p` for all `n` passes to the limit at `p`. -/
theorem limsup_le_of_epigraph {Dn : ℕ → LSC d} {D : LSC d} (h : Tendsto Dn atTop (𝓝 D)) {F : ℕ → ℝ≥0∞} {W : Set (Space d × Space d)} (hW : IsOpen W)
    (hF : ∀ n, ∀ p ∈ W, F n ≤ Dn n p) {p : Space d × Space d} (hp : p ∈ W) : limsup F atTop ≤ D p := by
  obtain ⟨q, hq, hlim⟩ := ((lsc_tendsto_iff Dn D).1 h).2 p
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup ((hq.eventually (hW.mem_nhds hp)).mono fun n hn => hF n _ hn)

theorem tendsto_setDist_of_approx {Dn : ℕ → LSC d} {D : LSCMetric (Space d)} (h : Tendsto Dn atTop (𝓝 D.toEpigraph)) {A B U V : Set (Space d)}
    (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty) (hAB : Disjoint A B) (hU : IsOpen U) (hV : IsOpen V)
    (hAU : ∀ x ∈ A, x ∈ nonsing D.toExtMetric → ∀ e : ℝ≥0∞, 0 < e → ∃ x' ∈ U, D (x', x) < e)
    (hBV : ∀ x ∈ B, x ∈ nonsing D.toExtMetric → ∀ e : ℝ≥0∞, 0 < e → ∃ x' ∈ V, D (x', x) < e)
    {F : ℕ → ℝ≥0∞} (hF1 : ∀ n, setDist (Dn n) A B ≤ F n) (hF2 : ∀ n, ∀ x ∈ U, ∀ y ∈ V, F n ≤ Dn n (x, y)) :
    Tendsto F atTop (𝓝 (setDist D A B)) := by
  refine tendsto_of_le_liminf_of_limsup_le ((setDist_le_liminf h hA hB).trans (liminf_le_liminf (Eventually.of_forall hF1))) ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq D.lowerSemicontinuous hA hB hA' hB'
  rw [hxy]
  refine ENNReal.le_of_forall_pos_le_add fun η hη hfin => ?_
  have hne : x ≠ y := fun he => disjoint_left.1 hAB hx (he ▸ hy)
  have hc : ∀ u v, D (u, v) = D (v, u) := D.toExtMetric.comm
  have ht : ∀ u v w, D (u, w) ≤ D (u, v) + D (v, w) := D.toExtMetric.triangle
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hη).ne'
  obtain ⟨x', hx', h1⟩ := hAU x hx (mem_nonsing_iff.2 ⟨y, hne.symm, hfin⟩) _ hη2
  obtain ⟨y', hy', h2⟩ := hBV y hy (mem_nonsing_iff.2 ⟨x, hne, (hc y x).trans_lt hfin⟩) _ hη2
  calc limsup F atTop ≤ D (x', y') := limsup_le_of_epigraph h (hU.prod hV) (fun n p hp => hF2 n p.1 hp.1 p.2 hp.2) (p := (x', y')) ⟨hx', hy'⟩
    _ ≤ D (x', x) + (D (x, y) + D (y, y')) := (ht x' x y').trans (add_le_add le_rfl (ht x y y'))
    _ ≤ (η : ℝ≥0∞) / 2 + (D (x, y) + (η : ℝ≥0∞) / 2) := add_le_add h1.le (add_le_add le_rfl ((hc y y').trans_lt h2).le)
    _ = D (x, y) + ((η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2) := by ring
    _ = D (x, y) + η := by rw [ENNReal.add_halves]

theorem continuous_seminorm (N : Seminorm ℝ (Space d)) : Continuous N := by
  have h := N.convexOn.continuousOn_interior (E := Space d)
  rw [interior_univ] at h
  exact continuousOn_univ.1 h

/-- The closed balls of a norm are compact. -/
theorem isCompact_seminorm_le (N : Seminorm ℝ (Space d)) (hN : ∀ x, N x = 0 → x = 0) (z : Space d) (r : ℝ) : IsCompact {x | N (x - z) ≤ r} := by
  have hc := continuous_seminorm N
  obtain ⟨m, hm, hmN⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Metric.sphere (0 : Space d) 1, m ≤ N x := by
    rcases (Metric.sphere (0 : Space d) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : Space d) 1).exists_isMinOn hne hc.continuousOn
      refine ⟨N x, lt_of_le_of_ne (apply_nonneg N x) fun h0 => ?_, fun y hy => hmin hy⟩
      rw [hN x h0.symm] at hx
      simp at hx
  have hle : ∀ x, m * ‖x‖ ≤ N x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx' := norm_pos_iff.2 hx
      have h1 := hmN (‖x‖⁻¹ • x) (by simp [norm_smul, hx'.ne'])
      rw [map_smul_eq_mul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hx'] at h1
      exact h1
  refine (isCompact_closedBall z (r / m)).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
  rw [mem_closedBall_iff_norm, le_div_iff₀ hm, mul_comm]
  exact (hle _).trans hx

/-- If `r` is not inner bad, the points of the closed ball are limits for `D` of points of the open ball. -/
theorem approx_of_not_innerBad {D : ExtMetric (Space d)} {N : Seminorm ℝ (Space d)} {z : Space d} {r : ℝ} (h : ¬ InnerBad D N z r) :
    ∀ x ∈ {x | N (x - z) ≤ r}, x ∈ nonsing D → ∀ e : ℝ≥0∞, 0 < e → ∃ x' ∈ {x | N (x - z) < r}, D (x', x) < e := by
  intro x hx hxn e he
  rcases lt_or_eq_of_le (show N (x - z) ≤ r from hx) with h1 | h1
  · exact ⟨x, h1, by rwa [D.self]⟩
  · by_contra hno
    push Not at hno
    exact h ⟨x, hxn, h1, e, he, hno⟩

/-- `eq:crossball` for `D_f`, every real `ξ`. -/
theorem crossT_plDist_le (hd : 3 ≤ d) (ξ : ℝ) (f : C(Space d, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x y : Space d} (hx : x ∈ cbox (0 : Space d) a) (hy : y ∉ cbox (0 : Space d) b) : crossT (fun p => plDist ξ f p.1 p.2) a b ≤ plDist ξ f x y := by
  have he : ∀ u v, plDist ξ f u v = pathMet 1 (ξ • f) (u, v) := fun u v => by
    rw [pathMet_apply, ← plDist_eq 1 (ξ • f).continuous]
    simp only [plDist, PositiveQMetric.weightedLength, HigherDimLQGMetric.lfppLen, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul]
  have hr := (pathMetric_locallyRegular hd one_pos (ξ • f)).1.2.2.1
  have h := crossT_le_of_length hr.isLength hr.continuous_val ha hab hx hy
  simpa only [he] using h

/-- **Lemma 15.16** (`lem:epidist`). -/
theorem setDist_tendsto_of_epigraph (hd : 3 ≤ d) {Dn : ℕ → LSC d} {D : LSCMetric (Space d)} (h : Tendsto Dn atTop (𝓝 D.toEpigraph)) :
    (∀ A B : Set (Space d), IsCompact A → IsCompact B → setDist D A B ≤ liminf (fun n => setDist (Dn n) A B) atTop) ∧
    (∀ (N N' : Seminorm ℝ (Space d)) (z z' : Space d) (r r' : ℝ), (∀ x, N x = 0 → x = 0) → (∀ x, N' x = 0 → x = 0) → 0 < r → 0 < r' →
      Disjoint {x | N (x - z) ≤ r} {x | N' (x - z') ≤ r'} → ¬ InnerBad D.toExtMetric N z r → ¬ InnerBad D.toExtMetric N' z' r' →
        Tendsto (fun n => setDist (Dn n) {x | N (x - z) ≤ r} {x | N' (x - z') ≤ r'}) atTop (𝓝 (setDist D {x | N (x - z) ≤ r} {x | N' (x - z') ≤ r'}))) ∧
    ∀ (ξ : ℝ) (c : ℕ → ℝ) (f : ℕ → C(Space d, ℝ)), (∀ n, 0 < c n) → (∀ n p, Dn n p = ENNReal.ofReal (c n) * plDist ξ (f n) p.1 p.2) →
      ∀ M : Seminorm ℝ (Space d), (∀ (x : Space d) (r : ℝ), 0 ≤ r → (M x ≤ r ↔ ∀ i, |x i| ≤ r)) → ∀ a b : ℝ, 0 < a → a < b →
        ¬ InnerBad D.toExtMetric M 0 a → ¬ OuterBad D.toExtMetric M 0 b → Tendsto (fun n => crossT (Dn n) a b) atTop (𝓝 (crossT D a b)) := by
  refine ⟨fun A B hA hB => setDist_le_liminf h hA hB, ?_, ?_⟩
  · intro N N' z z' r r' hN hN' hr hr' hdis hi hi'
    have hc := continuous_seminorm N
    have hc' := continuous_seminorm N'
    refine tendsto_setDist_of_approx h (isCompact_seminorm_le N hN z r) (isCompact_seminorm_le N' hN' z' r') ⟨z, by simpa using hr.le⟩ ⟨z', by simpa using hr'.le⟩
      hdis (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const) (approx_of_not_innerBad hi) (approx_of_not_innerBad hi')
      (fun n => le_rfl) fun n x hx y hy => ?_
    exact iInf₂_le_of_le x (show N (x - z) < r from hx).le (iInf₂_le y (show N' (y - z') < r' from hy).le)
  · intro ξ c f hcn hDn M hM a b ha hab hi ho
    have hb := ha.trans hab
    have hc := continuous_seminorm M
    have hbox : ∀ (x : Space d) {r : ℝ}, 0 ≤ r → (x ∈ cbox (0 : Space d) r ↔ M x ≤ r) := fun x r hr => by
      rw [hM x r hr]; exact forall_congr' fun i => by simp
    have hsph : ∀ x : Space d, x ∈ lsph (0 : Space d) b → M x = b := fun x hx => by
      have h1 := (mem_lsph_zero_iff hb).1 hx
      refine le_antisymm ((hbox x hb.le).1 hx.1) ?_
      rw [← h1]
      exact (mem_cbox_zero_iff (apply_nonneg M x)).1 ((hbox x (apply_nonneg M x)).2 le_rfl)
    refine tendsto_setDist_of_approx h (isCompact_cbox 0 a) (isCompact_lsph 0 b) (cbox_nonempty ha.le) (lsph_nonempty (by omega) hb.le)
      (U := {x | M x < a}) (V := {x | b < M x}) (disjoint_left.2 fun x hx hx' => ?_) (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
      (fun x hx hxn e he => ?_) (fun x hx hxn e he => ?_) (fun n => le_rfl) fun n x hx y hy => ?_
    · linarith [(hbox x ha.le).1 hx, hsph x hx']
    · obtain ⟨x', h1, h2⟩ := approx_of_not_innerBad hi x (by simpa using (hbox x ha.le).1 hx) hxn e he
      exact ⟨x', by simpa using h1, h2⟩
    · by_contra hno
      push Not at hno
      exact ho ⟨x, hxn, by simpa using hsph x hx, e, he, fun y hy => hno y (by simpa using hy)⟩
    · have he : (Dn n : Space d × Space d → ℝ≥0∞) = fun p => ENNReal.ofReal (c n) * plDist ξ (f n) p.1 p.2 := funext (hDn n)
      change setDist (Dn n) _ _ ≤ _
      rw [he, setDist_mul _ (ENNReal.ofReal_pos.2 (hcn n)).ne' ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (crossT_plDist_le hd ξ (f n) ha hab ((hbox x ha.le).2 (show M x < a from hx).le) fun h1 => not_le.2 (show b < M y from hy) ((hbox y hb.le).1 h1))

end NonposCharge.Proofs
