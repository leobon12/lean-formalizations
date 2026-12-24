import StrongConfluence.LfpPath

/-!
# Limits of LFPP, pathwise part 2: the smooth rule (M2) for epigraph limits

If `a_n⁻¹ lfpp ξ φ_n → D` and `a_n⁻¹ lfpp ξ ψ_n → D'`, `ψ_n - φ_n → f` locally uniformly, `f` continuous and `D'` a length metric, then `D' = e^{ξf} · D` (`weyl_of_limits`).
The local comparisons of `LfpPath` are summed along a path (`chain`): partition sums then give `ℓ_{D'}(P) = ∫_P w dℓ_D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ}

/-- A subadditive function of intervals which is locally below a superadditive one is globally below it. -/
theorem chain {u v : ℝ → ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) (hu : ∀ r s t, a ≤ r → r ≤ s → s ≤ t → t ≤ b → u r t ≤ u r s + u s t)
    (hv : ∀ r s t, a ≤ r → r ≤ s → s ≤ t → t ≤ b → v r s + v s t ≤ v r t)
    (hloc : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ s s', a ≤ s → s ≤ s' → s' ≤ b → |s - t| < δ → |s' - t| < δ → u s s' ≤ v s s') : u a b ≤ v a b := by
  set T : Set ℝ := {t | t ∈ Icc a b ∧ u a t ≤ v a t} with hT
  have haT : a ∈ T := by
    obtain ⟨δ, hδ, h⟩ := hloc a (left_mem_Icc.2 hab)
    exact ⟨left_mem_Icc.2 hab, h a a le_rfl le_rfl hab (by simpa using hδ) (by simpa using hδ)⟩
  have hbd : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  have hc : sSup T ∈ Icc a b := ⟨le_csSup hbd haT, csSup_le ⟨a, haT⟩ fun t ht => ht.1.2⟩
  obtain ⟨δ, hδ, h⟩ := hloc _ hc
  obtain ⟨t, htT, ht⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (sub_lt_self (sSup T) hδ)
  have htc : t ≤ sSup T := le_csSup hbd htT
  have step : ∀ t', t ≤ t' → t' ≤ b → |t' - sSup T| < δ → t' ∈ T := fun t' h1 h2 h3 => by
    refine ⟨⟨htT.1.1.trans h1, h2⟩, (hu a t t' le_rfl htT.1.1 h1 h2).trans ((add_le_add htT.2 (h t t' htT.1.1 h1 h2 ?_ h3)).trans (hv a t t' le_rfl htT.1.1 h1 h2))⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  set t' := min b (sSup T + δ / 2)
  have h1 : t' ∈ T := step t' (le_min htT.1.2 (by linarith)) (min_le_left _ _) (by
    rw [abs_of_nonneg (sub_nonneg.2 (le_min hc.2 (by linarith)))]
    linarith [min_le_right b (sSup T + δ / 2)])
  have h2 : t' ≤ sSup T := le_csSup hbd h1
  have h3 : t' = b := by
    rcases min_choice b (sSup T + δ / 2) with h | h
    · exact h
    · exfalso; rw [show t' = _ from h] at h2; linarith
  exact h3 ▸ h1.2

/-- Lengths are compared by comparing the distances of the points of the curve. -/
theorem len_le_of_forall {D D' : ExtMetric (Space d)} {P : ℝ → Space d} {s t : ℝ} {C : ℝ≥0∞} (h : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, r ≤ r' → D (P r, P r') ≤ C * D' (P r, P r')) :
    D.len P s t ≤ C * D'.len P s t := by
  refine iSup_le fun p => ?_
  have h1 : ∀ i ∈ Finset.range p.1, edist ((D.pt ∘ P) (p.2.1 (i + 1))) ((D.pt ∘ P) (p.2.1 i)) ≤ C * edist ((D'.pt ∘ P) (p.2.1 (i + 1))) ((D'.pt ∘ P) (p.2.1 i)) := fun i _ => by
    rw [edist_comm, edist_comm ((D'.pt ∘ P) _)]
    exact h _ (p.2.2.2 i) _ (p.2.2.2 (i + 1)) (p.2.2.1 (Nat.le_succ i))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact eVariationOn.sum_le p.2.2.1 p.2.2.2

/-- For a length metric the distance is the infimum of lengths of curves. -/
theorem le_of_forall_len {D' : ExtMetric (Space d)} (hD' : D'.IsLength) {x y : Space d} {e C : ℝ≥0∞} (hC : C ≠ ∞) (hC0 : C ≠ 0)
    (h : ∀ (P : ℝ → Space d) (a b : ℝ), D'.IsCurve P a b → D'.len P a b ≠ ∞ → P a = x → P b = y → e ≤ C * D'.len P a b) : e ≤ C * D' (x, y) := by
  have h1 := weyl_const D' hD' one_pos x y
  rw [ENNReal.ofReal_one, one_mul] at h1
  rw [← h1, mul_comm, ← ENNReal.div_le_iff hC0 hC]
  refine le_weyl fun P a b hP hL ha hb => ?_
  have h2 : arcIntegral D' (fun _ => (1 : ℝ)) P hP hL = D'.len P a b := by
    unfold arcIntegral
    rw [lintegral_const, ENNReal.ofReal_one, one_mul]
    exact curveArclengthMeasure_univ (D'.pt ∘ P) hP.1 hP.2 hL
  rw [h2, ENNReal.div_le_iff hC0 hC, mul_comm]
  exact h P a b hP hL ha hb

/-- `D' ≤ (w + small) D` for close pairs near every point. -/
def LocLe (D D' : ExtMetric (Space d)) (w : Space d → ℝ) : Prop :=
  ∀ x₀ : Space d, ∀ η : ℝ, 0 < η → ∃ U ∈ 𝓝 x₀, ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ x ∈ U, ∀ y ∈ U, D (x, y) < κ → D' (x, y) ≤ ENNReal.ofReal (Real.exp η * w x₀) * D (x, y)

/-- near a time of a curve everything is close -/
theorem exists_delta {D : LSCMetric (Space d)} (hB : Barrier D) {P : ℝ → Space d} {a b : ℝ} (hP : D.toExtMetric.IsCurve P a b) {t : ℝ} (ht : t ∈ Icc a b) {U : Set (Space d)} (hU : U ∈ 𝓝 (P t))
    {κ : ℝ≥0∞} (hκ : 0 < κ) : ∃ δ > 0, ∀ s ∈ Icc a b, |s - t| < δ → P s ∈ U ∧ ∀ s' ∈ Icc a b, |s' - t| < δ → D (P s, P s') < κ := by
  have h1 := hB.continuousOn hP.2 t ht hU
  have h2 := EMetric.tendsto_nhds.1 (hP.2 t ht) (κ / 2) (ENNReal.half_pos hκ.ne')
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem h1 h2)
  refine ⟨δ, hδ, fun s hs hst => ⟨(h ⟨hst, hs⟩).1, fun s' hs' hst' => ?_⟩⟩
  have h3 := ENNReal.add_lt_add (h ⟨hst, hs⟩).2 (h ⟨hst', hs'⟩).2
  rw [ENNReal.add_halves] at h3
  refine (edist_triangle_right (D.toExtMetric.pt (P s)) (D.toExtMetric.pt (P s')) (D.toExtMetric.pt (P t))).trans_lt h3

theorem lintegral_Ioc_add (μ : Measure ℝ) (g : ℝ → ℝ≥0∞) {r s t : ℝ} (h1 : r ≤ s) (h2 : s ≤ t) : ∫⁻ x in Ioc r s, g x ∂μ + ∫⁻ x in Ioc s t, g x ∂μ = ∫⁻ x in Ioc r t, g x ∂μ := by
  rw [← Ioc_union_Ioc_eq_Ioc h1 h2, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

variable {w : Space d → ℝ}

theorem exists_nhds_weight (hw : Continuous w) (hpos : ∀ x, 0 < w x) (x₀ : Space d) {η : ℝ} (hη : 0 < η) : {z | w x₀ ≤ Real.exp η * w z ∧ w z ≤ Real.exp η * w x₀} ∈ 𝓝 x₀ := by
  have h1 : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  refine inter_mem ?_ ?_
  · exact ((continuous_const.mul hw).tendsto x₀).eventually (Ici_mem_nhds (by change w x₀ < Real.exp η * w x₀; nlinarith [hpos x₀]))
  · exact (hw.tendsto x₀).eventually (Iic_mem_nhds (by nlinarith [hpos x₀]))

/-- **`D' ≤ w · D`.** -/
theorem le_weyl_of_locLe {D : LSCMetric (Space d)} {D' : ExtMetric (Space d)} (hB : Barrier D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (h : LocLe D.toExtMetric D' w) (p : Space d × Space d) :
    D' p ≤ weyl D.toExtMetric w p := by
  refine le_weyl fun P a b hP hL ha hb => ?_
  have key : ∀ η : ℝ, 0 < η → D' p ≤ ENNReal.ofReal (Real.exp (2 * η)) * arcIntegral D.toExtMetric w P hP hL := fun η hη => by
    set μ := curveArclengthMeasure (D.toExtMetric.pt ∘ P) hP.1 hP.2 hL
    have h1 := chain (u := fun s t => D' (P s, P t)) (v := fun s t => ENNReal.ofReal (Real.exp (2 * η)) * ∫⁻ x in Ioc s t, ENNReal.ofReal (w (P x)) ∂μ) hP.1
      (fun r s t _ _ _ _ => D'.triangle _ _ _) (fun r s t _ h1 h2 _ => by rw [← mul_add, lintegral_Ioc_add μ _ h1 h2]) (fun t ht => by
        obtain ⟨U, hU, κ, hκ, hUκ⟩ := h (P t) η hη
        obtain ⟨δ, hδ, hd⟩ := exists_delta hB hP ht (inter_mem hU (exists_nhds_weight hw hpos (P t) hη)) hκ
        refine ⟨δ, hδ, fun s s' h1 h2 h3 h4 h5 => ?_⟩
        have hs : s ∈ Icc a b := ⟨h1, h2.trans h3⟩
        have hs' : s' ∈ Icc a b := ⟨h1.trans h2, h3⟩
        refine (hUκ _ (hd s hs h4).1.1 _ (hd s' hs' h5).1.1 ((hd s hs h4).2 s' hs' h5)).trans ?_
        have h6 : D (P s, P s') ≤ μ (Ioc s s') := by
          rw [curveArclengthMeasure_Ioc _ hP.1 hP.2 hL hs hs' h2]
          exact D.toExtMetric.le_len P h2
        calc _ ≤ ENNReal.ofReal (Real.exp η * w (P t)) * μ (Ioc s s') := mul_le_mul' le_rfl h6
          _ = ∫⁻ _ in Ioc s s', ENNReal.ofReal (Real.exp η * w (P t)) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in Ioc s s', ENNReal.ofReal (Real.exp (2 * η)) * ENNReal.ofReal (w (P x)) ∂μ := by
              refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              refine ENNReal.ofReal_le_ofReal ?_
              have h7 := (hd x ⟨h1.trans hx.1.le, hx.2.trans h3⟩ (by rw [abs_lt] at *; constructor <;> linarith [hx.1, hx.2])).1.2.1
              rw [two_mul, Real.exp_add, mul_assoc]
              exact mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    rw [ha, hb] at h1
    exact h1.trans (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (2 * η)) * arcIntegral D.toExtMetric w P hP hL) (𝓝[>] 0) (𝓝 (1 * arcIntegral D.toExtMetric w P hP hL)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (2 * η))) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp (2 * 0)))) := (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη => key η hη)

/-- **`w · D ≤ D'`** for a length metric `D'`, from the reverse local comparison. -/
theorem weyl_le_of_locLe {D : LSCMetric (Space d)} {D' : LSCMetric (Space d)} (hB : Barrier D') (hD' : D'.toExtMetric.IsLength) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (h : LocLe D'.toExtMetric D.toExtMetric fun x => (w x)⁻¹) (p : Space d × Space d) : weyl D.toExtMetric w p ≤ D' p := by
  have key : ∀ η : ℝ, 0 < η → weyl D.toExtMetric w p ≤ ENNReal.ofReal (Real.exp (2 * η)) * D' p := fun η hη => by
    refine le_of_forall_len hD' ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (x := p.1) (y := p.2) fun P a b hP hL ha hb => ?_
    -- local comparison along the curve
    have loc : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ s ∈ Icc a b, |s - t| < δ → (w (P s) ≤ Real.exp η * w (P t)) ∧
        ∀ s' ∈ Icc a b, |s' - t| < δ → D (P s, P s') ≤ ENNReal.ofReal (Real.exp η * (w (P t))⁻¹) * D' (P s, P s') := fun t ht => by
      obtain ⟨U, hU, κ, hκ, hUκ⟩ := h (P t) η hη
      obtain ⟨δ, hδ, hd⟩ := exists_delta hB hP ht (inter_mem hU (exists_nhds_weight hw hpos (P t) hη)) hκ
      exact ⟨δ, hδ, fun s hs h4 => ⟨(hd s hs h4).1.2.2, fun s' hs' h5 => hUκ _ (hd s hs h4).1.1 _ (hd s' hs' h5).1.1 ((hd s hs h4).2 s' hs' h5)⟩⟩
    have sub : ∀ {s s' t δ r : ℝ}, |s - t| < δ → |s' - t| < δ → r ∈ Icc s s' → |r - t| < δ := fun h1 h2 h3 => by
      rw [abs_lt] at *; constructor <;> linarith [h3.1, h3.2]
    have hP1 : D.toExtMetric.IsCurve P a b := by
      refine ⟨hP.1, fun t ht => EMetric.tendsto_nhds.2 fun ε hε => ?_⟩
      obtain ⟨δ, hδ, hd⟩ := loc t ht
      have h1 : Tendsto (fun s => ENNReal.ofReal (Real.exp η * (w (P t))⁻¹) * edist ((D'.toExtMetric.pt ∘ P) s) ((D'.toExtMetric.pt ∘ P) t)) (𝓝[Icc a b] t) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp η * (w (P t))⁻¹)) (tendsto_iff_edist_tendsto_0.1 (hP.2 t ht)) (Or.inr ENNReal.ofReal_ne_top)
        rwa [mul_zero] at this
      filter_upwards [h1.eventually (gt_mem_nhds hε), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s h2 h3 h4
      exact ((hd s h3 h4).2 t ht (by simpa using hδ)).trans_lt h2
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hP.1) (hw.comp_continuousOn (hB.continuousOn hP.2))
    have hL1 : D.toExtMetric.len P a b ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL) (chain (u := fun s t => D.toExtMetric.len P s t)
        (v := fun s t => ENNReal.ofReal (Real.exp η * (w (P t₀))⁻¹) * D'.toExtMetric.len P s t) hP.1 (fun r s t _ h1 h2 _ => (D.toExtMetric.len_add P h1 h2).ge)
        (fun r s t _ h1 h2 _ => by rw [← mul_add, D'.toExtMetric.len_add P h1 h2]) fun t ht => ?_)
      obtain ⟨δ, hδ, hd⟩ := loc t ht
      refine ⟨δ, hδ, fun s s' h1 h2 h3 h4 h5 => len_le_of_forall fun r hr r' hr' _ => ?_⟩
      refine ((hd r ⟨h1.trans hr.1, hr.2.trans h3⟩ (sub h4 h5 hr)).2 r' ⟨h1.trans hr'.1, hr'.2.trans h3⟩ (sub h4 h5 hr')).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (hpos _) (hmin ht)) (Real.exp_pos _).le
    rw [← show (P a, P b) = p from Prod.ext ha hb]
    refine (weyl_le D.toExtMetric w hP1 hL1).trans ?_
    set μ := curveArclengthMeasure (D.toExtMetric.pt ∘ P) hP1.1 hP1.2 hL1 with hμ
    have h1 := chain (u := fun s t => ∫⁻ x in Ioc s t, ENNReal.ofReal (w (P x)) ∂μ) (v := fun s t => ENNReal.ofReal (Real.exp (2 * η)) * D'.toExtMetric.len P s t) hP.1
      (fun r s t _ h1 h2 _ => (lintegral_Ioc_add μ _ h1 h2).ge) (fun r s t _ h1 h2 _ => by rw [← mul_add, D'.toExtMetric.len_add P h1 h2]) (fun t ht => by
        obtain ⟨δ, hδ, hd⟩ := loc t ht
        refine ⟨δ, hδ, fun s s' h1 h2 h3 h4 h5 => ?_⟩
        calc _ ≤ ∫⁻ _ in Ioc s s', ENNReal.ofReal (Real.exp η * w (P t)) ∂μ := setLIntegral_mono' measurableSet_Ioc fun x hx =>
                ENNReal.ofReal_le_ofReal (hd x ⟨h1.trans hx.1.le, hx.2.trans h3⟩ (sub h4 h5 ⟨hx.1.le, hx.2⟩)).1
          _ = ENNReal.ofReal (Real.exp η * w (P t)) * D.toExtMetric.len P s s' := by
              rw [setLIntegral_const, curveArclengthMeasure_Ioc _ hP1.1 hP1.2 hL1 ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2]; rfl
          _ ≤ ENNReal.ofReal (Real.exp η * w (P t)) * (ENNReal.ofReal (Real.exp η * (w (P t))⁻¹) * D'.toExtMetric.len P s s') := by
              gcongr
              exact len_le_of_forall fun r hr r' hr' _ => (hd r ⟨h1.trans hr.1, hr.2.trans h3⟩ (sub h4 h5 hr)).2 r' ⟨h1.trans hr'.1, hr'.2.trans h3⟩ (sub h4 h5 hr')
          _ = _ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := hpos (P t); positivity)]
              congr 2
              rw [two_mul, Real.exp_add]; field_simp [(hpos (P t)).ne'])
    refine le_trans (le_of_eq ?_) h1
    change ∫⁻ x, ENNReal.ofReal (w (P x)) ∂μ = ∫⁻ x in Ioc a b, ENNReal.ofReal (w (P x)) ∂μ
    rw [← Proofs.arclengthMeasure_sub hP1.1 hP1.2 hL1 le_rfl hP1.1 le_rfl hP1.2 hL1]
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (2 * η)) * D' p) (𝓝[>] 0) (𝓝 (1 * D' p)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (2 * η))) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp (2 * 0)))) := (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη => key η hη)

/-- the local comparison in the form `LocLe` -/
theorem locLe_of_limits {ξ : ℝ} (hξ : 0 < ξ) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {φ ψ : ℕ → C(Space d, ℝ)} {D D' : LSCMetric (Space d)}
    (hF : Tendsto (fun n => lfppEpi ξ (a n) (φ n)) atTop (𝓝 D.toEpigraph)) (hF' : Tendsto (fun n => lfppEpi ξ (a n) (ψ n)) atTop (𝓝 D'.toEpigraph)) {f : Space d → ℝ} (hf : Continuous f)
    (hfn : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ψ n z ≤ φ n z + f z + ε) : LocLe D.toExtMetric D'.toExtMetric fun x => Real.exp (ξ * f x) := by
  intro x₀ η hη
  have h1 : ∀ᶠ z in 𝓝 x₀, f z < f x₀ + η / ξ / 2 := (hf.tendsto x₀).eventually (gt_mem_nhds (by have := div_pos hη hξ; linarith))
  obtain ⟨R, hR, hRf⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  obtain ⟨κ, hκ, h⟩ := local_compare hξ.le ha hF hF' (x₀ := x₀) hR (m := f x₀ + η / ξ) ((hfn (η / ξ / 2) (by positivity)).mono fun n hn z hz => by
    have h2 : f z < f x₀ + η / ξ / 2 := hRf hz
    linarith [hn z])
  refine ⟨_, Metric.ball_mem_nhds x₀ (half_pos hR), κ, hκ, fun x hx y _ hxy => (h x hx y hxy).trans_eq ?_⟩
  congr 2
  rw [← Real.exp_add]; congr 1; field_simp; ring

/-- **The smooth rule (M2) for limits of LFPP metrics.** -/
theorem weyl_of_limits {ξ : ℝ} (hξ : 0 < ξ) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {φ ψ : ℕ → C(Space d, ℝ)} {D D' : LSCMetric (Space d)}
    (hF : Tendsto (fun n => lfppEpi ξ (a n) (φ n)) atTop (𝓝 D.toEpigraph)) (hF' : Tendsto (fun n => lfppEpi ξ (a n) (ψ n)) atTop (𝓝 D'.toEpigraph)) {f : Space d → ℝ} (hf : Continuous f)
    (hfn : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, |ψ n z - φ n z - f z| ≤ ε) (hD' : D'.toExtMetric.IsLength) (p : Space d × Space d) :
    D' p = weyl D.toExtMetric (fun x => Real.exp (ξ * f x)) p := by
  have hw : Continuous fun x => Real.exp (ξ * f x) := by fun_prop
  refine le_antisymm (le_weyl_of_locLe (barrier hF) hw (fun _ => Real.exp_pos _) (locLe_of_limits hξ ha hF hF' hf fun ε hε => (hfn ε hε).mono fun n hn z => ?_) p)
    (weyl_le_of_locLe (barrier hF') hD' hw (fun _ => Real.exp_pos _) ?_ p)
  · linarith [(abs_le.1 (hn z)).2]
  · have h := locLe_of_limits hξ ha hF' hF hf.neg fun ε hε => (hfn ε hε).mono fun n hn z => by
      have := (abs_le.1 (hn z)).1
      change φ n z ≤ ψ n z + -f z + ε
      linarith
    intro x₀ η hη
    obtain ⟨U, hU, κ, hκ, h1⟩ := h x₀ η hη
    refine ⟨U, hU, κ, hκ, fun x hx y hy hxy => ?_⟩
    have h2 := h1 x hx y hy hxy
    simp only [Pi.neg_apply, mul_neg, Real.exp_neg] at h2
    exact h2

end StrongConfluence.Lfp
