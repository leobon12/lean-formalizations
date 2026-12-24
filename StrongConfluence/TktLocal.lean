import StrongConfluence.TktMin

/-!
# Toolkit: exit costs, local equality of internal metrics, small balls

The local equality is proved for all constraints `S ⊇ F'` at once, with one `ε`: `S = U` open is clause (c), `S = univ` says that `D` itself is locally `D^{[F']}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Tkt
variable {d : ℕ} {D : ExtMetric (Space d)} {S T F F' U V A B : Set (Space d)} {x y : Space d} {P K : ℝ → Space d} {L r t : ℝ}

/-! ### Exit costs -/

/-- **The exit cost**, in the stronger form with one point in `F`: `inf {D(u,v) : u ∈ F, |u - v| ≥ a} > 0`. -/
theorem exists_sep_pos (hD : Reg D) (hF : IsCompact F) {a : ℝ} (ha : 0 < a) : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ F, ∀ v, a ≤ dist u v → ENNReal.ofReal m ≤ D (u, v) := by
  obtain ⟨m, hm, h⟩ := exists_sep hD hF ha
  obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hm
  refine ⟨q, by exact_mod_cast hq0, fun u hu v hv => ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  by_contra hlt
  exact absurd (h u hu v ((not_le.1 hlt).trans hq)) (not_lt.2 (dist_comm u v ▸ hv))

/-- Exit cost: from the compact `F` to the outside of the open set `V ⊇ F`. -/
theorem exists_exit_pos (hD : Reg D) (hF : IsCompact F) (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ F, ∀ v ∉ V, ENNReal.ofReal m ≤ D (u, v) := by
  obtain ⟨δ, hδ, hsub⟩ := hF.exists_thickening_subset_open hV hFV
  obtain ⟨m, hm, h⟩ := exists_sep_pos hD hF hδ
  refine ⟨m, hm, fun u hu v hv => h u hu v ?_⟩
  by_contra hlt
  exact hv (hsub (Metric.mem_thickening_iff.2 ⟨u, hu, by rw [dist_comm]; exact not_le.1 hlt⟩))

/-- A compact set and a disjoint closed set have positive distance, for `D` and so for every constraint. -/
theorem setDist_pos (hD : Reg D) (hA : IsCompact A) (hB : IsClosed B) (hAB : Disjoint A B) : 0 < setDist D A B := by
  obtain ⟨m, hm, h⟩ := exists_exit_pos hD hA hB.isOpen_compl (disjoint_left.1 hAB)
  exact (ENNReal.ofReal_pos.2 hm).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => h x hx y (by simpa using hy))

theorem intSetDist_pos (hD : Reg D) (hA : IsCompact A) (hB : IsClosed B) (hAB : Disjoint A B) : 0 < intSetDist D S A B :=
  (setDist_pos hD hA hB hAB).trans_le (iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => le_intDist)

/-! ### Lower semicontinuity with a compact constraint -/

theorem lowerSemicontinuous_intDist (hD : Reg D) (hF : IsCompact F) : LowerSemicontinuous fun p : Space d × Space d => intDist D F p.1 p.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun s p hs hp => ?_
  refine (intDist_le_liminf hD (G := fun _ => F) (fun _ => hF) antitone_const (iInter_const F)
    ((continuous_fst.tendsto p).comp hp) ((continuous_snd.tendsto p).comp hp)).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall fun n => hs n).frequently

theorem lowerSemicontinuous_inMet (hD : Reg D) (hF : IsCompact F) (hx : x ∈ F) : LowerSemicontinuous fun y => inMet D F (x, y) := by
  simp only [inMet_of_mem hx]
  exact (lowerSemicontinuous_intDist hD hF).comp (by fun_prop : Continuous fun y : Space d => (x, y))

/-! ### Clause (c): local equality -/

/-- An arc which starts at a point `x`, and is shorter than the exit cost of `V` from `x`, stays in `V`. -/
theorem IsArc.mapsTo_of_short (h : IsArc D S P L) {m : ℝ} (hm : ∀ v ∉ V, ENNReal.ofReal m ≤ D (P 0, v)) (hL : L < m) : MapsTo P (Icc 0 L) V := fun t ht => by
  by_contra hv
  have h1 := (hm _ hv).trans (h.dist_le (left_mem_Icc.2 h.1) ht)
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1, ENNReal.ofReal_le_ofReal_iff ht.1] at h1
  linarith [ht.2]

/-- **Clause (c), local equality.** `F` compact, `F ⊆ int F'`: there is `ε > 0` such that for every constraint `S ⊇ F'` and all `x ∈ F`, all `y`: if `D^{[S]}(x,y) < ε`, or if
`D^{[F']}(x,y) < ε`, then the two are equal. (`F'` need not be compact.) -/
theorem local_eq (hD : Reg D) (hF : IsCompact F) (hFF' : F ⊆ interior F') : ∃ ε : ℝ, 0 < ε ∧ ∀ S, F' ⊆ S → ∀ x ∈ F, ∀ y,
    (intDist D S x y < ENNReal.ofReal ε ∨ intDist D F' x y < ENNReal.ofReal ε) → intDist D S x y = intDist D F' x y := by
  obtain ⟨ε, hε, h⟩ := exists_exit_pos hD hF isOpen_interior hFF'
  refine ⟨ε, hε, fun S hS x hx y hy => le_antisymm (intDist_anti hS x y) ?_⟩
  have hy' : intDist D S x y < ENNReal.ofReal ε := hy.elim id (intDist_anti hS x y).trans_lt
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨P, L, hP, h0, rfl, hL⟩ := exists_arc_lt (lt_min hc hy')
  have hL' : L < ε := (ENNReal.ofReal_lt_ofReal_iff hε).1 (hL.trans_le (min_le_right _ _))
  have hPV : MapsTo P (Icc 0 L) F' := (hP.mapsTo_of_short (V := interior F') (by rw [h0]; exact h x hx) hL').mono_right interior_subset
  have h1 := (hP.of_mapsTo hPV).intDist_le (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1)
  rw [zero_sub, abs_neg, abs_of_nonneg hP.1, h0] at h1
  exact h1.trans_lt (hL.trans_le (min_le_left _ _))

/-- The same for the metrics `inMet`; for `S = univ` the left side is `D`. -/
theorem local_eq_inMet (hD : Reg D) (hF : IsCompact F) (hFF' : F ⊆ interior F') : ∃ ε : ℝ, 0 < ε ∧ ∀ S, F' ⊆ S → ∀ x ∈ F, ∀ y,
    (inMet D S (x, y) < ENNReal.ofReal ε ∨ inMet D F' (x, y) < ENNReal.ofReal ε) → inMet D S (x, y) = inMet D F' (x, y) := by
  obtain ⟨ε, hε, h⟩ := local_eq hD hF hFF'
  refine ⟨ε, hε, fun S hS x hx y hy => ?_⟩
  have hx' := interior_subset (hFF' hx)
  rw [inMet_of_mem hx', inMet_of_mem (hS hx')] at *
  exact h S hS x hx y hy

/-- `D` itself is locally `D^{[F']}`. -/
theorem local_eq_univ (hD : Reg D) (hF : IsCompact F) (hFF' : F ⊆ interior F') : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ F, ∀ y,
    (D (x, y) < ENNReal.ofReal ε ∨ intDist D F' x y < ENNReal.ofReal ε) → D (x, y) = intDist D F' x y := by
  obtain ⟨ε, hε, h⟩ := local_eq hD hF hFF'
  refine ⟨ε, hε, fun x hx y hy => ?_⟩
  rw [← intDist_univ hD.isLength] at *
  exact h univ (subset_univ _) x hx y hy

/-- `D` and `D_U` have the same small distances near a compact `F ⊂ U`. -/
theorem local_eq_open (hD : Reg D) (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ F, ∀ y,
    (D (x, y) < ENNReal.ofReal ε ∨ inMet D U (x, y) < ENNReal.ofReal ε) → D (x, y) = inMet D U (x, y) := by
  obtain ⟨ε, hε, h⟩ := local_eq_univ hD hF (hFU.trans hU.interior_eq.superset)
  refine ⟨ε, hε, fun x hx y hy => ?_⟩
  rw [inMet_of_mem (hFU hx)] at *
  exact h x hx y hy

/-- `x_i → x` in `U` for the Euclidean topology and `(x_i)` is Cauchy for `D_U` imply `D_U(x_i,x) → 0`. With `U = univ`: for `D`. -/
theorem tendsto_inMet_of_cauchy (hD : Reg D) (hU : IsOpen U) {u : ℕ → Space d} (hu : ∀ n, u n ∈ U) (hx : x ∈ U) (hlim : Tendsto u atTop (𝓝 x))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, inMet D U (u m, u n) ≤ ENNReal.ofReal ε) : Tendsto (fun n => inMet D U (u n, x)) atTop (𝓝 0) := by
  have hF : IsCompact (insert x (range u)) := hlim.isCompact_insert_range
  have hFU : insert x (range u) ⊆ U := insert_subset hx (range_subset_iff.2 hu)
  obtain ⟨F', hF', hsub, hF'U⟩ := exists_compact_between hF hU hFU
  obtain ⟨ε, hε, h⟩ := local_eq_inMet hD hF hsub
  refine ENNReal.tendsto_atTop_zero.2 fun δ hδ => ?_
  obtain ⟨δ', hδ0, hδ'⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    exact ⟨q, by exact_mod_cast hq0, by rw [ENNReal.ofReal_coe_nnreal]; exact hq.le⟩
  obtain ⟨N, hN⟩ := hc (min δ' (ε / 2)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hnF : u n ∈ insert x (range u) := mem_insert_of_mem _ (mem_range_self n)
  have h1 : ∀ m ≥ N, inMet D F' (u n, u m) ≤ ENNReal.ofReal (min δ' (ε / 2)) := fun m hm => by
    have h2 := hN n hn m hm
    rw [← h U hF'U _ hnF _ (Or.inl (h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith [min_le_right δ' (ε / 2)]))))]
    exact h2
  have h3 : inMet D F' (u n, x) ≤ ENNReal.ofReal (min δ' (ε / 2)) :=
    (lowerSemicontinuous_inMet hD hF' (interior_subset (hsub hnF))).isClosed_preimage _ |>.mem_of_tendsto hlim
      ((eventually_ge_atTop N).mono fun m hm => h1 m hm)
  exact (inMet_anti hF'U _ _).trans (h3.trans ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hδ'))

/-- The same for `D`. -/
theorem tendsto_of_cauchy (hD : Reg D) {u : ℕ → Space d} (hlim : Tendsto u atTop (𝓝 x))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, D (u m, u n) ≤ ENNReal.ofReal ε) : Tendsto (fun n => D (u n, x)) atTop (𝓝 0) := by
  have h := tendsto_inMet_of_cauchy hD isOpen_univ (fun n => mem_univ (u n)) (mem_univ x) hlim
  rw [inMet_univ hD.isLength] at h
  exact h hc

/-- Metric convergence implies Euclidean convergence (also for `D^{[S]}`, by `le_inMet`). -/
theorem tendsto_euclid (hD : Reg D) {u : ℕ → Space d} (h : Tendsto (fun n => D (u n, x)) atTop (𝓝 0)) : Tendsto u atTop (𝓝 x) :=
  (hD.continuous_val.tendsto (D.pt x)).comp (tendsto_iff_edist_tendsto_0.2 h)

end StrongConfluence.Tkt
