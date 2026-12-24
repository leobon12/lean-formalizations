import AlmostSureLFPP.LocCore

/-!
# Step J19 (b): limits of curves, `main_b : Skel.StJ19b d`

The curves are parametrized on `[0,1]` with constant speed. For one weight `f_i` of `exists_weight` with `K = S` the limit `E_i` is positive off the diagonal of `S`, so the curves are equicontinuous. Then every increment `D(Q s, Q t)` is at most `C(1+o(1))` times the lower limit of the increments of the curves.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs BoundedContinuousFunction
open HigherDimLFPP.DGZ (cbox obox)
open LQGMetric.MetricGeometry
open Metric (infDist)
open scoped ENNReal NNReal unitInterval

namespace AlmostSureLFPP.Loc
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-- parametrization on `[0,1]` with constant speed, the same ends and the same trace -/
theorem exists_unit_param (D : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) :
    ∃ R : ℝ → Space d, D.IsCurve R 0 1 ∧ R 0 = P a ∧ R 1 = P b ∧ tr R 0 1 = tr P a b ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → D.len R s t = ENNReal.ofReal (t - s) * D.len P a b := by
  obtain ⟨Q, τ, hQ, hτ, himg, heq, hlen⟩ := exists_length_param D hP hL
  set L := (D.len P a b).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have ha := left_mem_Icc.2 hP.1
  have hb := right_mem_Icc.2 hP.1
  have h0 : τ a = 0 := by
    obtain ⟨t, ht, h1⟩ : (0 : ℝ) ∈ τ '' Icc a b := himg ▸ left_mem_Icc.2 hL0
    exact le_antisymm (h1 ▸ hτ ha ht ht.1) (himg ▸ mem_image_of_mem τ ha : τ a ∈ Icc 0 L).1
  have h1 : τ b = L := by
    obtain ⟨t, ht, h1⟩ : L ∈ τ '' Icc a b := himg ▸ right_mem_Icc.2 hL0
    exact le_antisymm (himg ▸ mem_image_of_mem τ hb : τ b ∈ Icc 0 L).2 (h1 ▸ hτ ht hb ht.2)
  have hmaps : MapsTo (fun s => L * s) (Icc 0 1) (Icc 0 L) := fun s hs => ⟨mul_nonneg hL0 hs.1, mul_le_of_le_one_right hL0 hs.2⟩
  have hsurj : (fun s => L * s) '' Icc 0 1 = Icc 0 L := by
    refine hmaps.image_subset.antisymm fun x hx => ?_
    rcases hL0.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← h] at hx ⊢; simpa using (le_antisymm hx.2 hx.1).symm⟩
    · exact ⟨x / L, ⟨div_nonneg hx.1 hL0, (div_le_one h).2 hx.2⟩, mul_div_cancel₀ x h.ne'⟩
  refine ⟨fun s => Q (L * s), ⟨zero_le_one, hQ.2.comp (by fun_prop) hmaps⟩, ?_, ?_, ?_, fun s t hs hst ht => ?_⟩
  · simp only [mul_zero]; rw [heq ha, Function.comp_apply, h0]
  · simp only [mul_one]; rw [heq hb, Function.comp_apply, h1]
  · change (Q ∘ fun s => L * s) '' Icc 0 1 = P '' Icc a b
    rw [image_comp, hsurj, ← himg, ← image_comp]
    exact (heq.image_eq).symm
  · have h2 := curveLength_comp_of_continuousOn_monotoneOn (D.pt ∘ Q) (φ := fun s => L * s) hst (by fun_prop) fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hL0
    refine Eq.trans h2 ((hlen (L * s) (L * t) (mul_nonneg hL0 hs) (by gcongr) (mul_le_of_le_one_right hL0 ht)).trans ?_)
    rw [← mul_sub, mul_comm, ENNReal.ofReal_mul (sub_nonneg.2 hst), hLdef, ENNReal.ofReal_toReal hL]

/-- Arzelà-Ascoli -/
theorem exists_unif_subseq {K : Set (Space d)} (hK : IsCompact K) (P : ℕ → C(I, Space d)) (hPK : ∀ n s, P n s ∈ K) (hequi : Equicontinuous fun n s => P n s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : C(I, Space d), TendstoUniformly (fun n s => P (φ n) s) Q atTop := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact I (Space d)
  let B : ℕ → I →ᵇ Space d := fun n => e (P n)
  have hA : Equicontinuous ((↑) : range B → I → Space d) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := Metric.equicontinuousAt_iff.mp (hequi s) ε hε
    refine ⟨δ, hδ, fun t ht f => ?_⟩
    obtain ⟨n, hn⟩ := f.property
    rw [← hn]
    exact hcontrol t ht n
  have hcompact : IsCompact (closure (range B)) := BoundedContinuousFunction.arzela_ascoli K hK _ (by rintro f t ⟨n, rfl⟩; exact hPK n t) hA
  obtain ⟨q, _, φ, hφ, hq⟩ := hcompact.tendsto_subseq fun n => subset_closure (mem_range_self n)
  have hQ : Tendsto (fun n => P (φ n)) atTop (𝓝 (e.symm q)) := by
    have hh := e.toHomeomorph.symm.continuous.continuousAt.tendsto.comp hq
    change Tendsto (fun n => e.symm (e (P (φ n)))) atTop (𝓝 (e.symm q)) at hh
    simpa only [IsometryEquiv.symm_apply_apply] using hh
  exact ⟨φ, hφ, e.symm q, ContinuousMap.tendsto_iff_tendstoUniformly.mp hQ⟩

/-- curves of bounded speed for metrics which separate the points of `K` uniformly are equicontinuous -/
theorem equicontinuous_of_sep (T : ℕ → ExtMetric (Space d)) {K : Set (Space d)} (P : ℕ → C(I, Space d)) (hPK : ∀ n s, P n s ∈ K) {M : ℝ} (hM : 0 ≤ M)
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K, ε ≤ dist x y → ENNReal.ofReal b < T n (x, y))
    (hsp : ∀ n s t, T n (P n s, P n t) ≤ ENNReal.ofReal (M * dist s t)) : Equicontinuous fun n s => P n s := by
  intro s
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨b, hb, hev⟩ := hsep ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hfin : Equicontinuous (fun n : Fin N => (P n : I → Space d)) := equicontinuous_finite.mpr fun n => (P n).continuous
  obtain ⟨δ, hδ, hδc⟩ := Metric.equicontinuousAt_iff.mp (hfin s) ε hε
  refine ⟨min δ (b / (M + 1)), lt_min hδ (by positivity), fun t ht n => ?_⟩
  by_cases hn : n < N
  · exact hδc t (ht.trans_le (min_le_left _ _)) ⟨n, hn⟩
  · refine lt_of_not_ge fun hfar => ?_
    have h1 := (hN n (not_lt.1 hn) _ (hPK n s) _ (hPK n t) hfar).trans_le (hsp n s t)
    have h2 := (ENNReal.ofReal_lt_ofReal_iff').1 h1
    have h3 : dist s t < b / (M + 1) := by rw [dist_comm]; exact ht.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [h2.1, dist_nonneg (x := s) (y := t)]

theorem main_b (d : ℕ) : StJ19b d := by
  intro _ ψ C f D φ hLim S hS P a b l ℓ hl hP
  obtain ⟨E, hE, hcomp⟩ := hLim.lim
  have hψ := hLim.pos
  have hC : 0 < C := zero_lt_one.trans_le hLim.one_le
  have hSne : S.Nonempty := ⟨_, (hP 0).1.mapsTo (left_mem_Icc.2 (hP 0).1.curve.1)⟩
  choose R hR hR0 hR1 hRtr hRlen using fun n => exists_unit_param _ (hP n).1.curve (hP n).1.finite
  have hRS : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, R n s ∈ S := fun n s hs => by
    obtain ⟨t, ht, h⟩ : R n s ∈ tr (P n) (a n) (b n) := hRtr n ▸ mem_image_of_mem _ hs
    exact h ▸ (hP n).1.mapsTo ht
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ n, l n ≤ m := by
    obtain ⟨m, hm⟩ := hl.bddAbove_range
    exact ⟨max m 0, le_max_right _ _, fun n => (hm (mem_range_self n)).trans (le_max_left _ _)⟩
  -- lengths for the weights
  have hS0 : ∀ x ∈ S, infDist x S ≤ 1 := fun x hx => by rw [Metric.infDist_zero_of_mem hx]; exact zero_le_one
  have hinc : ∀ (i : ℕ) (η : ℝ), (∀ x, infDist x S ≤ 1 → |f i x| ≤ η) → ∀ n s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      (pathMet ψ (φ n + f i)).len (R n) s t ≤ ENNReal.ofReal (Real.exp (ψ * η)) * (ENNReal.ofReal (t - s) * ENNReal.ofReal (l n)) := fun i η hi n s t hs hst ht => by
    refine (len_add_le hψ.le (φ n) (f i) (Bind.isCurve_sub (hR n) hs hst ht) fun u hu => (abs_le.1 (hi _ (hS0 _ (hRS n u ⟨hs.trans hu.1, hu.2.trans ht⟩)))).2).trans ?_
    rw [hRlen n s t hs hst ht]
    gcongr
    exact (hP n).2
  have hspeed : ∀ (i : ℕ) (η : ℝ), (∀ x, infDist x S ≤ 1 → |f i x| ≤ η) → ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      pathMet ψ (φ n + f i) (R n s, R n t) ≤ ENNReal.ofReal (Real.exp (ψ * η) * m * dist s t) := by
    intro i η hi n
    have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → pathMet ψ (φ n + f i) (R n s, R n t) ≤ ENNReal.ofReal (Real.exp (ψ * η) * m * dist s t) := fun s t hs hst ht => by
      refine ((ExtMetric.le_len _ (R n) hst).trans (hinc i η hi n s t hs hst ht)).trans ?_
      rw [← ENNReal.ofReal_mul (sub_nonneg.2 hst), ← ENNReal.ofReal_mul (Real.exp_pos _).le, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (t - s) * l n ≤ (t - s) * m := mul_le_mul_of_nonneg_left (hm n) (sub_nonneg.2 hst)
      calc _ ≤ Real.exp (ψ * η) * ((t - s) * m) := by gcongr
        _ = _ := by ring
    intro s hs t ht
    rcases le_total s t with h | h
    · exact key s t hs.1 h ht.2
    · rw [ExtMetric.comm, dist_comm]; exact key t s ht.1 h hs.2
  -- compactness
  obtain ⟨i₀, hi1, -, hi3, -⟩ := exists_weight hψ hLim.dir D hLim.cont hS hSne (r := 1) (η := 1) one_pos one_pos 1
  let F : ℕ → C(I, Space d) := fun n => ⟨fun s => R n s, (((pathMet_isCurve_iff _ _ _ _ _).1 (hR n)).2).domRestrict⟩
  have hsep : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, ε ≤ dist x y → ENNReal.ofReal b < pathMet ψ (φ n + f i₀) (x, y) := by
    intro ε hε
    have hA : IsCompact ((S ×ˢ S) ∩ {p : Space d × Space d | ε ≤ dist p.1 p.2}) := (hS.prod hS).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    obtain ⟨b, hb, hbE⟩ := LSCMetric.compact_positive_lower_bound hA (E i₀).2 (fun p hp => by
      refine lt_of_lt_of_le ?_ (hcomp i₀ p).1
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' fun h0 => ?_
      rcases hi3 p.1 p.2 ((hS0 _ hp.1.1).trans (by norm_num)) with h1 | h1
      · rw [h0, ENNReal.ofReal_one] at h1; exact absurd h1 (by simp)
      · rw [h0, mul_zero, nonpos_iff_eq_zero] at h1
        have h2 : p.1 = p.2 := (D.toExtMetric.eq_zero_iff _ _).1 h1
        have h3 : ε ≤ dist p.1 p.2 := hp.2
        rw [h2, dist_self] at h3; linarith)
    refine ⟨b / 2, half_pos hb, (eventually_gt (hE i₀) hA (B := ENNReal.ofReal (b / 2)) fun p hp => ((ENNReal.ofReal_lt_ofReal_iff hb).2 (half_lt_self hb)).trans_le (hbE p hp)).mono fun n hn x hx y hy hxy => hn (x, y) ⟨⟨hx, hy⟩, hxy⟩⟩
  obtain ⟨s, hs, Q, hQ⟩ := exists_unif_subseq hS F (fun n t => hRS n t t.2)
    (equicontinuous_of_sep (fun n => pathMet ψ (φ n + f i₀)) F (fun n t => hRS n t t.2) (M := Real.exp (ψ * 1) * m) (by positivity) hsep fun n u v => hspeed i₀ 1 hi1 n u u.2 v v.2)
  let q : ℝ → Space d := fun t => Q (projIcc 0 1 zero_le_one t)
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => R (s k) t) atTop (𝓝 (q t)) := fun t ht => by
    have h := hQ.tendsto_at ⟨t, ht⟩
    simp only [q, projIcc_of_mem _ ht]; exact h
  have hqS : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ S := fun t ht => hS.isClosed.mem_of_tendsto (hq t ht) (Eventually.of_forall fun k => hRS _ t ht)
  -- increments
  have hlow : ∀ η : ℝ, 0 < η → ∃ i, (∀ x, infDist x S ≤ 1 → |f i x| ≤ η) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      D (q u, q v) ≤ liminf (fun k => ENNReal.ofReal (Real.exp (ψ * η) * C) * pathMet ψ (φ (s k) + f i) (R (s k) u, R (s k) v)) atTop := by
    intro η hη
    obtain ⟨i, h1, -, h3, -⟩ := exists_weight hψ hLim.dir D hLim.cont hS hSne (r := 1) (η := η) one_pos hη (C * (Real.exp (ψ * η) * m) + 1)
    refine ⟨i, h1, fun u hu v hv => ?_⟩
    have h4 : E i (q u, q v) ≤ liminf (fun k => pathMet ψ (φ (s k) + f i) (R (s k) u, R (s k) v)) atTop :=
      Appendix.EpigraphFun.le_liminf_of_tendsto ((hE i).comp hs.tendsto_atTop) (fun k => (R (s k) u, R (s k) v)) (q u, q v) ((hq u hu).prodMk_nhds (hq v hv))
    have h5 : expWeight ψ (f i) D (q u, q v) ≤ ENNReal.ofReal C * E i (q u, q v) := by
      have := mul_le_mul_right (hcomp i (q u, q v)).1 (ENNReal.ofReal C)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne', ENNReal.ofReal_one, one_mul] at this
    have h6 : liminf (fun k => pathMet ψ (φ (s k) + f i) (R (s k) u, R (s k) v)) atTop ≤ ENNReal.ofReal (Real.exp (ψ * η) * m) :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hspeed i η h1 (s k) u hu v hv).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (Real.dist_le_of_mem_Icc_01 hu hv))))
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    rcases h3 (q u) (q v) ((hS0 _ (hqS u hu)).trans (by norm_num)) with h7 | h7
    · exfalso
      have h8 := h7.trans (h5.trans (mul_le_mul_right (h4.trans h6) _))
      rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
      linarith
    · refine h7.trans ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      gcongr
      exact h5.trans (mul_le_mul_right h4 _)
  -- the limit is a `D`-curve
  have hqD : D.toExtMetric.IsCurve q 0 1 := by
    obtain ⟨i, h1, h2⟩ := hlow 1 one_pos
    refine ⟨zero_le_one, LipschitzOnWith.continuousOn (K := (Real.exp (ψ * 1) * C * (Real.exp (ψ * 1) * m)).toNNReal) fun u hu v hv => ?_⟩
    change D (q u, q v) ≤ _
    refine (h2 u hu v hv).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => (mul_le_mul_right (hspeed i 1 h1 (s k) u hu v hv) _).trans ?_))
    rw [← ENNReal.ofReal_mul (by positivity), edist_dist, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hlen : D.toExtMetric.len q 0 1 ≤ ENNReal.ofReal (C * ℓ) := by
    have h1 : ∀ η : ℝ, 0 < η → D.toExtMetric.len q 0 1 ≤ ENNReal.ofReal (Real.exp (ψ * η) * C * (Real.exp (ψ * η) * ℓ)) := by
      intro η hη
      obtain ⟨i, h1, h2⟩ := hlow η hη
      have hc : 0 < Real.exp (ψ * η) * C := by positivity
      have h3 := Appendix.curveLength_le_liminf_of_increments (l := atTop) (D := fun x y => D (x, y)) (Di := fun k x y => (pathMet ψ (φ (s k) + f i)).scale _ hc (x, y)) (P := q) (Pi := fun k => R (s k)) (a := 0) (b := 1)
        fun u v hu huv hv => h2 u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩
      have hl' (G : ExtMetric (Space d)) (P : ℝ → Space d) : HigherDimLQGMetric.curveLengthWith (fun x y => G (x, y)) P 0 1 = G.len P 0 1 := HigherDimLQGMetric.curveLengthWith_edist (G.pt ∘ P) 0 1
      have h4 : D.toExtMetric.len q 0 1 ≤ liminf (fun k => ((pathMet ψ (φ (s k) + f i)).scale _ hc).len (R (s k)) 0 1) atTop := by
        rw [← hl' D.toExtMetric]; simp only [← hl']; exact h3
      refine h4.trans ?_
      have h5 : Tendsto (fun k => ENNReal.ofReal (Real.exp (ψ * η) * C * (Real.exp (ψ * η) * l (s k)))) atTop (𝓝 (ENNReal.ofReal (Real.exp (ψ * η) * C * (Real.exp (ψ * η) * ℓ)))) :=
        ENNReal.tendsto_ofReal (((hl.comp hs.tendsto_atTop).const_mul _).const_mul _)
      rw [← h5.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      simp only [ExtMetric.len_scale]
      rw [ENNReal.ofReal_mul hc.le]
      gcongr
      refine (hinc i η h1 (s k) 0 1 le_rfl zero_le_one le_rfl).trans ?_
      rw [sub_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (ψ * η) * C * (Real.exp (ψ * η) * ℓ))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (ψ * 0) * C * (Real.exp (ψ * 0) * ℓ)))) :=
      ENNReal.tendsto_ofReal (((by fun_prop : Continuous fun η : ℝ => Real.exp (ψ * η) * C * (Real.exp (ψ * η) * ℓ)).tendsto 0).mono_left nhdsWithin_le_nhds)
    simp only [mul_zero, Real.exp_zero, one_mul] at h2
    exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono h1)
  refine ⟨s, q, 0, 1, hs, ⟨hqD, (hlen.trans_lt ENNReal.ofReal_lt_top).ne, fun t ht => hqS t ht⟩, hlen, ?_, ?_, fun ρ hρ => ?_⟩
  · simpa only [hR0] using hq 0 ⟨le_rfl, zero_le_one⟩
  · simpa only [hR1] using hq 1 ⟨zero_le_one, le_rfl⟩
  · filter_upwards [Metric.tendstoUniformly_iff.1 hQ ρ hρ] with k hk
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, |q t j - R (s k) t j| ≤ ρ := fun t ht j => by
      have h2 := hk ⟨t, ht⟩
      rw [dist_eq_norm] at h2
      simp only [q, projIcc_of_mem _ ht]
      exact (PiLp.norm_apply_le (Q ⟨t, ht⟩ - F (s k) ⟨t, ht⟩) j).trans h2.le
    rw [← hRtr (s k)]
    constructor
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, mem_image_of_mem _ ht, h1 t ht⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, mem_image_of_mem _ ht, fun j => by rw [abs_sub_comm]; exact h1 t ht j⟩

end AlmostSureLFPP.Loc
