import StrongConfluence.TktMet

/-!
# Toolkit, clause (b): minimizers between closed sets with a compact constraint

Existence needs `Reg D` and a compact constraint `F`. All other statements hold for every constraint `S` (also `S = univ`, which is `D` itself), without topology.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Tkt
variable {d : ℕ} {D : ExtMetric (Space d)} {S T F A B : Set (Space d)} {x y : Space d} {P K : ℝ → Space d} {L M η t u : ℝ}

/-! ### Existence -/

/-- **Clause (b), existence.** `F` compact, `A`, `B` closed, `D^{[F]}(A,B) < ∞`: the infimum is attained by a path in `F`, parametrized by length. (`A`, `B` need not lie in `F`.) -/
theorem exists_minimizer (hD : Reg D) (hF : IsCompact F) (hA : IsClosed A) (hB : IsClosed B) (h : intSetDist D F A B < ∞) :
    ∃ (K : ℝ → Space d) (L : ℝ), IsMinimizer D F A B K L := by
  have hc : Tendsto (fun n : ℕ => intSetDist D F A B + ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 (intSetDist D F A B)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using tendsto_const_nhds.add h1
  choose P l hP h0 h1 hl using fun n : ℕ => exists_arc_set_lt (D := D) (S := F) (A := A) (B := B)
    (ENNReal.lt_add_right h.ne (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne')
  obtain ⟨⟨x₀, y₀⟩, -, φ, hφ, hlim⟩ := (hF.prod hF).tendsto_subseq (x := fun n => (P n 0, P n (l n)))
    fun n => ⟨(hP n).2 (left_mem_Icc.2 (hP n).1), (hP n).2 (right_mem_Icc.2 (hP n).1)⟩
  have hx : Tendsto (fun n => P (φ n) 0) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun n => P (φ n) (l (φ n))) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hlim
  obtain ⟨Q, l₀, hQ, hQF, hQ0, hQ1, hlen⟩ := limit_paths_decreasing hD (G := fun _ => F) (fun _ => hF) antitone_const (iInter_const F) id tendsto_id
    (fun n => P (φ n)) (fun n => l (φ n)) (fun n => (hP _).1) (fun n => (hP _).2) (fun n s hs s' hs' => (hP _).dist_le hs hs') hx hy
    (fun n => (hl _).le) (hc.comp hφ.tendsto_atTop) h
  have hfin : D.len Q 0 l₀ ≠ ∞ := ne_top_of_le_ne_top h.ne hlen
  obtain ⟨K, hK, hK0, hK1, -⟩ := exists_arc_of_curve hQ hfin hQF
  have hA' : K 0 ∈ A := by rw [hK0, hQ0]; exact hA.mem_of_tendsto hx (Eventually.of_forall fun n => h0 _)
  have hB' : K (D.len Q 0 l₀).toReal ∈ B := by rw [hK1, hQ1]; exact hB.mem_of_tendsto hy (Eventually.of_forall fun n => h1 _)
  exact ⟨K, _, hK, hA', hB', le_antisymm (by rw [ENNReal.ofReal_toReal hfin]; exact hlen) (intSetDist_le_len hK hA' hB')⟩

/-- Between two points: `D^{[F]}(x,y) < ∞` is attained by a geodesic of `D^{[F]}`. -/
theorem exists_geo_compact (hD : Reg D) (hF : IsCompact F) (h : intDist D F x y < ∞) :
    ∃ (P : ℝ → Space d) (L : ℝ), IsArc D F P L ∧ P 0 = x ∧ P L = y ∧ ENNReal.ofReal L = intDist D F x y := by
  rw [← intSetDist_singletons] at h
  obtain ⟨K, L, hK⟩ := exists_minimizer hD hF isClosed_singleton isClosed_singleton h
  exact ⟨K, L, hK.toIsArc, hK.left, hK.right, hK.length.trans (intSetDist_singletons _ _)⟩

/-! ### Length along a minimizer, for near-minimizers and any constraint -/

/-- The upper half of the length along a minimizer: `D^{[S]}(A,P(t)) ≤ t`. -/
theorem IsArc.dist_left_le (h : IsArc D S P M) (hA : P 0 ∈ A) (ht : t ∈ Icc 0 M) : intSetDist D S A {P t} ≤ ENNReal.ofReal t := by
  refine (iInf₂_le _ hA).trans ((iInf₂_le _ (mem_singleton _)).trans ((h.intDist_le (left_mem_Icc.2 h.1) ht).trans ?_))
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1]

/-- The lower half of the length along a minimizer: an arc from `A` to `B` of length `M ≤ L + η`, `L ≤ D^{[S]}(A,B)`: `t - η ≤ D^{[S]}(A,P(t))`. -/
theorem IsArc.le_dist_left (h : IsArc D S P M) (hB : P M ∈ B) (hL : ENNReal.ofReal L ≤ intSetDist D S A B) (hM : M ≤ L + η) (ht : t ∈ Icc 0 M) :
    ENNReal.ofReal (t - η) ≤ intSetDist D S A {P t} := by
  refine le_iInf₂ fun a ha => le_iInf₂ fun p hp => ?_
  rw [mem_singleton_iff.1 hp]
  have h1 := h.intDist_le ht (right_mem_Icc.2 h.1)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
  have h2 : ENNReal.ofReal L ≤ intDist D S a (P t) + ENNReal.ofReal (M - t) :=
    hL.trans ((iInf₂_le a ha).trans ((iInf₂_le _ hB).trans ((intDist_triangle a (P t) (P M)).trans (add_le_add le_rfl h1))))
  refine (ENNReal.ofReal_le_ofReal (by linarith : t - η ≤ L - (M - t))).trans ?_
  rw [ENNReal.ofReal_sub _ (sub_nonneg.2 ht.2)]
  exact tsub_le_iff_right.2 h2

/-- The length along a minimizer seen from `B`: `M - t - η ≤ D^{[S]}(P(t),B) ≤ M - t`. -/
theorem IsArc.dist_right (h : IsArc D S P M) (hA : P 0 ∈ A) (hB : P M ∈ B) (hL : ENNReal.ofReal L ≤ intSetDist D S A B) (hM : M ≤ L + η) (ht : t ∈ Icc 0 M) :
    ENNReal.ofReal (M - t - η) ≤ intSetDist D S {P t} B ∧ intSetDist D S {P t} B ≤ ENNReal.ofReal (M - t) := by
  have hr := h.reverse
  have ht' : M - t ∈ Icc 0 M := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e : M - (M - t) = t := by ring
  have h1 := hr.le_dist_left (A := B) (B := A) (L := L) (η := η) (by simpa using hA) (by rwa [intSetDist_comm]) hM ht'
  have h2 := hr.dist_left_le (A := B) (by simpa using hB) ht'
  simp only [e] at h1 h2
  rw [intSetDist_comm] at h1 h2
  exact ⟨h1, h2⟩

/-- Moving one point: `D^{[S]}(A,y) ≤ D^{[S]}(A,x) + D^{[S]}(x,y)`. -/
theorem intSetDist_triangle_right (A : Set (Space d)) (x y : Space d) : intSetDist D S A {y} ≤ intSetDist D S A {x} + intDist D S x y := by
  simp only [intSetDist, iInf_singleton, ENNReal.iInf_add]
  exact le_iInf₂ fun a ha => (iInf₂_le a ha).trans (intDist_triangle a x y)

/-! ### Minimizers -/

namespace IsMinimizer

theorem le_dist (h : IsMinimizer D S A B K L) : ENNReal.ofReal L ≤ intDist D S (K 0) (K L) :=
  h.length.le.trans ((iInf₂_le _ h.left).trans (iInf₂_le _ h.right))

/-- A minimizer is a geodesic of the constrained metric. -/
theorem isGeo (h : IsMinimizer D S A B K L) : IsGeo (inMet D S) K L := (h.toIsArc.isGeo_constrained Subset.rfl h.le_dist).1

/-- **Clause (b)**: it meets `A` only at time `0`, -/
theorem notMem_left (h : IsMinimizer D S A B K L) (ht : t ∈ Ioc 0 L) : K t ∉ A := fun hA => by
  have h1 := intSetDist_le_len (h.toIsArc.sub ht.1.le ht.2 le_rfl) (A := A) (B := B) (by simpa using hA) (by simpa using h.right)
  rw [← h.length, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 ht.2)] at h1
  linarith [ht.1]

/-- and `B` only at time `L`. -/
theorem notMem_right (h : IsMinimizer D S A B K L) (ht : t ∈ Ico 0 L) : K t ∉ B := fun hB => by
  have h1 := intSetDist_le_len (h.toIsArc.sub le_rfl ht.1 ht.2.le) (A := A) (B := B) (by simpa using h.left) (by simpa using hB)
  rw [← h.length, sub_zero, ENNReal.ofReal_le_ofReal_iff ht.1] at h1
  linarith [ht.2]

theorem preimage_left (h : IsMinimizer D S A B K L) : {t ∈ Icc 0 L | K t ∈ A} = {0} := by
  ext t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · by_contra h0; exact h.notMem_left ⟨lt_of_le_of_ne ht.1.1 (Ne.symm h0), ht.1.2⟩ ht.2
  · rw [mem_singleton_iff.1 ht]; exact ⟨left_mem_Icc.2 h.nonneg, h.left⟩

theorem preimage_right (h : IsMinimizer D S A B K L) : {t ∈ Icc 0 L | K t ∈ B} = {L} := by
  ext t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · by_contra h0; exact h.notMem_right ⟨ht.1.1, lt_of_le_of_ne ht.1.2 h0⟩ ht.2
  · rw [mem_singleton_iff.1 ht]; exact ⟨right_mem_Icc.2 h.nonneg, h.right⟩

theorem pos (h : IsMinimizer D S A B K L) (hAB : Disjoint A B) : 0 < L :=
  lt_of_le_of_ne h.nonneg fun h0 => disjoint_left.1 hAB h.left (h0 ▸ h.right : K 0 ∈ B)

/-- **The length along a minimizer**: `D^{[S]}(A,K(t)) = t`. -/
theorem dist_left (h : IsMinimizer D S A B K L) (ht : t ∈ Icc 0 L) : intSetDist D S A {K t} = ENNReal.ofReal t :=
  le_antisymm (h.toIsArc.dist_left_le h.left ht) (by simpa using h.toIsArc.le_dist_left (η := 0) h.right h.length.le (by rw [add_zero]) ht)

theorem dist_right (h : IsMinimizer D S A B K L) (ht : t ∈ Icc 0 L) : intSetDist D S {K t} B = ENNReal.ofReal (L - t) := by
  obtain ⟨h1, h2⟩ := h.toIsArc.dist_right (η := 0) h.left h.right h.length.le (by rw [add_zero]) ht
  exact le_antisymm h2 (by simpa using h1)

/-- `P` an arc in `S` from `A` to `B` of length `M ≤ L + η`: `D^{[S]}(P(t),K(u)) ≤ R` implies `|t - u| ≤ R + η`. The endpoints of `P` need not be those of `K`. -/
theorem abs_sub_le (h : IsMinimizer D S A B K L) (hP : IsArc D S P M) (hA : P 0 ∈ A) (hB : P M ∈ B) (hM : M ≤ L + η) {R : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Icc 0 M) (hu : u ∈ Icc 0 L) (hd : intDist D S (P t) (K u) ≤ ENNReal.ofReal R) : |t - u| ≤ R + η := by
  have hη : 0 ≤ η := by
    have h1 := intSetDist_le_len hP hA hB
    rw [← h.length, ENNReal.ofReal_le_ofReal_iff hP.1] at h1
    linarith
  have h1 := (hP.le_dist_left hB h.length.le hM ht).trans (intSetDist_triangle_right A (K u) (P t))
  rw [h.dist_left hu, intDist_comm] at h1
  have h2 := intSetDist_triangle_right (D := D) (S := S) A (P t) (K u)
  rw [h.dist_left hu] at h2
  have h3 := h1.trans (add_le_add le_rfl hd)
  have h4 := h2.trans (add_le_add (hP.dist_left_le hA ht) hd)
  rw [← ENNReal.ofReal_add hu.1 hR, ENNReal.ofReal_le_ofReal_iff (add_nonneg hu.1 hR)] at h3
  rw [← ENNReal.ofReal_add ht.1 hR, ENNReal.ofReal_le_ofReal_iff (add_nonneg ht.1 hR)] at h4
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- If the constraint costs nothing, a constrained minimizer is a minimizer of the larger constraint (for `T = univ`: of `D`). -/
theorem of_eq (h : IsMinimizer D S A B K L) (hST : S ⊆ T) (he : intSetDist D S A B ≤ intSetDist D T A B) : IsMinimizer D T A B K L :=
  ⟨h.toIsArc.mono hST, h.left, h.right, h.length.trans (le_antisymm he (intSetDist_anti hST A B))⟩

/-- A minimizer which stays in the smaller constraint is a minimizer there. -/
theorem of_mapsTo (h : IsMinimizer D T A B K L) (hST : S ⊆ T) (hS : MapsTo K (Icc 0 L) S) : IsMinimizer D S A B K L := by
  have h1 := h.toIsArc.of_mapsTo hS
  exact ⟨h1, h.left, h.right, le_antisymm (h.length.le.trans (intSetDist_anti hST A B)) (intSetDist_le_len h1 h.left h.right)⟩

theorem reverse (h : IsMinimizer D S A B K L) : IsMinimizer D S B A (fun u => K (L - u)) L :=
  ⟨h.toIsArc.reverse, by simpa using h.right, by simpa using h.left, h.length.trans (intSetDist_comm A B)⟩

/-- A minimizer for `D^{[T]}` inside `S ⊆ T` in place of `D` is the same thing. -/
theorem inMet_iff (hST : S ⊆ T) : IsMinimizer (inMet D T) S A B K L ↔ IsMinimizer D S A B K L :=
  ⟨fun h => ⟨(isArc_inMet_iff_of_subset hST).1 h.1, h.2, h.3, h.4.trans (intSetDist_inMet hST A B)⟩,
    fun h => ⟨(isArc_inMet_iff_of_subset hST).2 h.1, h.2, h.3, h.4.trans (intSetDist_inMet hST A B).symm⟩⟩

/-- For `S = univ`: a minimizer for `D(A,B)` is a geodesic of `D`. -/
theorem isGeo_univ (h : IsMinimizer D univ A B K L) (hD : D.IsLength) : IsGeo D K L := by have := h.isGeo; rwa [inMet_univ hD] at this

end IsMinimizer
end StrongConfluence.Tkt
