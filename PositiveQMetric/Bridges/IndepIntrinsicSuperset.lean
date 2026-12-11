import PositiveQMetric.Bridges.IndepIntrinsicInclusion

/-!
# INDEP-1, repair F1 (S): literal mixed success with smaller constants implies the test

"The event's probability is at least that of the auxiliary construction" (text line 3211):
the intrinsic test is sandwiched between literal mixed success with slightly smaller
coefficients and literal mixed success with the displayed ones, so its probability is
controlled by Proposition 13.8 (SV-14.14) without reproving it.

`intrinsic_of_mixedSuccess`: for the true local data (`dA = D[A]`, `eA = E[A]`,
`eKlim eK j = E[K_j]` with `K_j` a compact exhaustion of the working annulus), if `E` is a length
metric whose identity to the Euclidean topology is continuous, then
`MixedSuccess D E ε' A' C z r → IntrinsicSuccess dA eA eK ε A C z r` whenever
`ε' ≤ ε`, `0 ≤ A' < A` and `3 ≤ C`. Ingredients:

* `exists_rectArm_of_armOK`: a coded arm is an actual rectifiable arm of duration one;
* connectors have compact Euclidean images (continuity of `E.val`), hence lie in some `K_j`;
* `exists_near_seed`: a nonsingular seed that coincides with its contact is replaced by a nearby
  distinct point of a short path (length property, arclength reparametrization), which gives the
  Euclidean separation the test asks for.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

/-- **A coded arm is an actual arm.** -/
theorem exists_rectArm_of_armOK {d : ℕ} (D : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hδ : ∀ x y, δ x y = internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (P : ArmCodeSpace d) (hP : ArmOK δ z r P) :
    ∃ AD : RectArm D z r, AD.duration = 1 ∧ AD.curve = armPath P ∧
      D.len AD.curve 0 AD.duration ≤ armLen δ P ∧ armLen δ P ≠ ⊤ ∧ armLen δ P ≠ 0 := by
  obtain ⟨⟨hin, hout, N, hN⟩, hband⟩ := hP
  have hle : ∀ x y, D (x, y) ≤ δ x y := by
    intro x y
    rw [hδ]
    exact edist_le_internalEDist _ (D.pt x) (D.pt y)
  have hpath0 : armPath P 0 = P 0 := by
    simp only [armPath, IccExtend_of_mem _ _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)]
    rfl
  have hpath1 : armPath P 1 = P 1 := by
    simp only [armPath, IccExtend_of_mem _ _ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)]
    rfl
  have hlip : LipschitzOnWith N (D.pt ∘ armPath P) (Icc 0 1) := by
    intro s hs t ht
    change D (armPath P s, armPath P t) ≤ (N : ℝ≥0∞) * edist s t
    refine (hle _ _).trans ((hN s hs t ht).trans_eq ?_)
    rw [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg N), ENNReal.ofReal_coe_nnreal]
    norm_cast
  have hlen_le : armLen δ P ≤ ENNReal.ofReal ((N : ℝ) * (1 - 0)) :=
    Appendix.MetricSpeedBound.curveLength_le hN
  have hfin : armLen δ P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen_le
  have hDlen : D.len (armPath P) 0 1 ≤ armLen δ P := by
    rw [S14.len_eq_curveLengthWith]
    exact HigherDimLQGMetric.curveLengthWith_mono fun u v _ _ _ => hle _ _
  have hne01 : armPath P 0 ≠ armPath P 1 := by
    intro heq
    have h0 : ‖armPath P 0 - z‖ = r := by rw [hpath0]; exact hin
    have h1 : ‖armPath P 1 - z‖ = 2 * r := by rw [hpath1]; exact hout
    rw [heq] at h0
    linarith
  have hpos : armLen δ P ≠ 0 := by
    have h1 : δ (armPath P 0) (armPath P 1) ≤ armLen δ P :=
      HigherDimLQGMetric.le_curveLengthWith zero_le_one
    have h2 : 0 < D (armPath P 0, armPath P 1) :=
      pos_iff_ne_zero.mpr fun h => hne01 ((D.eq_zero_iff _ _).mp h)
    exact (h2.trans_le ((hle _ _).trans h1)).ne'
  refine ⟨{ duration := 1
            duration_pos := one_pos
            curve := armPath P
            metric_curve := ⟨zero_le_one, hlip.continuousOn⟩
            euclidean_continuous := P.continuous.Icc_extend'.continuousOn
            contained := fun t ht => by
              simp only [armPath, IccExtend_of_mem _ _ ht]
              exact hband _
            inner := by rw [hpath0]; exact hin
            outer := by rw [hpath1]; exact hout
            finite_length := lt_of_le_of_lt hDlen (lt_top_iff_ne_top.mpr hfin) },
    rfl, rfl, hDlen, hfin, hpos⟩

/-- Cost comparison with a strict reserve in the D-coefficient. -/
theorem cost_lt_of_reserve {ε ε' A A' : ℝ} {a a' b b' : ℝ≥0∞} (hε : ε' ≤ ε) (hA : A' < A)
    (hA0 : 0 ≤ A') (ha : a ≤ a') (ha' : a' ≠ ⊤) (hb : b ≤ b') (hb0 : b' ≠ 0) (hbt : b' ≠ ⊤) :
    ENNReal.ofReal ε' * a + ENNReal.ofReal A' * b < ENNReal.ofReal ε * a' + ENNReal.ofReal A * b' := by
  have h1 : ENNReal.ofReal ε' * a ≤ ENNReal.ofReal ε * a' :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal hε) ha
  have h2 : ENNReal.ofReal A' * b < ENNReal.ofReal A * b' := by
    calc ENNReal.ofReal A' * b ≤ ENNReal.ofReal A' * b' := mul_le_mul' le_rfl hb
      _ < ENNReal.ofReal A * b' := by
        rw [mul_comm (ENNReal.ofReal A'), mul_comm (ENNReal.ofReal A)]
        exact ENNReal.mul_lt_mul_right hb0 hbt
          ((ENNReal.ofReal_lt_ofReal_iff (hA0.trans_lt hA)).mpr hA)
  exact ENNReal.add_lt_add_of_le_of_lt
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ha' ha)) h1 h2

/-- A curve in the working annulus with compact Euclidean image lies in some `K_j`. -/
theorem exists_index_of_curve {d : ℕ} (E : ExtMetric (Fin d → ℝ)) (hvalE : Continuous E.val)
    {z : Fin d → ℝ} {r : ℝ} (K : ℕ → Set (Fin d → ℝ))
    (hKcov : ∀ S, IsCompact S → S ⊆ workingAnnulus z r → ∃ j, S ⊆ K j)
    {σ : ℝ → (Fin d → ℝ)} {a b : ℝ} (hσ : ContinuousOn (E.pt ∘ σ) (Icc a b))
    (hV : MapsTo σ (Icc a b) (workingAnnulus z r)) : ∃ j, MapsTo σ (Icc a b) (K j) := by
  have hc : ContinuousOn σ (Icc a b) := hvalE.comp_continuousOn hσ
  obtain ⟨j, hj⟩ := hKcov _ (isCompact_Icc.image_of_continuousOn hc) (image_subset_iff.mpr hV)
  exact ⟨j, fun t ht => hj (mem_image_of_mem σ ht)⟩

/-- **A nonsingular point has distinct nearby points at small internal cost.** For a length
metric with continuous identity to the Euclidean topology. -/
theorem exists_near_seed {d : ℕ} (E : ExtMetric (Fin d → ℝ)) (hvalE : Continuous E.val)
    (hEL : E.IsLength) {q : Fin d → ℝ} (hns : E.Nonsingular q) {ρ : ℝ} (hρ : 0 < ρ)
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ (Q : ℝ → E.Space) (h : ℝ), 0 ≤ h ∧ ContinuousOn Q (Icc 0 h) ∧ Q 0 = E.pt q ∧
      E.val (Q h) ≠ q ∧ MapsTo (E.val ∘ Q) (Icc 0 h) (Metric.ball q ρ) ∧
      curveLength Q 0 h < c := by
  obtain ⟨y, hyq, hfin⟩ := hns
  have hint : internalEDist univ (E.pt q) (E.pt y) < ⊤ := by
    rw [hEL q y]; exact hfin
  unfold internalEDist at hint
  obtain ⟨⟨γ, hγY⟩, hγ⟩ := iInf_lt_iff.mp hint
  set Γ : ℝ → E.Space := fun t => γ.extend t with hΓ
  have hΓc : ContinuousOn Γ (Icc 0 1) := γ.continuous_extend.continuousOn
  have hL : curveLength Γ 0 1 ≠ ⊤ := hγ.ne
  have hpos : 0 < curveLength Γ 0 1 := by
    have h1 : edist (Γ 0) (Γ 1) ≤ curveLength Γ 0 1 := edist_le_curveLength Γ zero_le_one
    have h2 : 0 < edist (Γ 0) (Γ 1) := by
      simp only [hΓ, Path.extend_zero, Path.extend_one]
      exact pos_iff_ne_zero.mpr fun h => hyq.symm ((E.eq_zero_iff _ _).mp h)
    exact h2.trans_le h1
  set Λ : ℝ := (curveLength Γ 0 1).toReal with hΛdef
  have hΛ : 0 < Λ := ENNReal.toReal_pos hpos.ne' hL
  set Q : ℝ → E.Space := lengthParam Γ 0 1 with hQdef
  have hQc : ContinuousOn Q (Icc 0 Λ) :=
    (lipschitzOnWith_lengthParam zero_le_one hΓc hL).continuousOn
  have hunit := hasUnitSpeedOn_lengthParam zero_le_one hΓc hL
  have hQ0 : Q 0 = E.pt q := by
    have h := lengthParam_variationOnFromTo hL (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    rw [variationOnFromTo.self] at h
    rw [hQdef, h]
    simp only [hΓ, Path.extend_zero]
  -- Euclidean continuity at the start
  have hcw : ContinuousWithinAt (E.val ∘ Q) (Icc 0 Λ) 0 :=
    (hvalE.comp_continuousOn hQc) 0 ⟨le_rfl, hΛ.le⟩
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousWithinAt_iff.mp hcw ρ hρ
  obtain ⟨c', hc'0, hc'pos, hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  set h₁ : ℝ := min (δ₀ / 2) (min Λ c') with hh₁
  have hc'p : 0 < c' := by
    rcases hc'0.lt_or_eq with h | h
    · exact h
    · rw [← h, ENNReal.ofReal_zero] at hc'pos; exact absurd hc'pos (lt_irrefl 0)
  have hh₁pos : 0 < h₁ := lt_min (by linarith) (lt_min hΛ hc'p)
  have hh₁Λ : h₁ ≤ Λ := (min_le_right _ _).trans (min_le_left _ _)
  have hval0 : E.val (Q 0) = q := by rw [hQ0]; rfl
  -- some point of `(0, h₁]` differs from the start
  have hex : ∃ h ∈ Ioc (0 : ℝ) h₁, Q h ≠ E.pt q := by
    by_contra hcon
    push Not at hcon
    have hconst : ∀ t ∈ Icc (0 : ℝ) h₁, Q t = E.pt q := by
      intro t ht
      rcases ht.1.lt_or_eq with h | h
      · exact hcon t ⟨h, ht.2⟩
      · rw [← h]; exact hQ0
    have hzero : curveLength Q 0 h₁ = 0 := by
      unfold curveLength
      refine (eVariationOn.eq_zero_iff Q).mpr fun x hx y hy => ?_
      rw [hconst x hx, hconst y hy, edist_self]
    have hunit' : curveLength Q 0 h₁ = ENNReal.ofReal (h₁ - 0) :=
      curveLength_of_hasUnitSpeedOn hunit ⟨le_rfl, hΛ.le⟩ ⟨hh₁pos.le, hh₁Λ⟩
    rw [hzero, sub_zero] at hunit'
    exact (ENNReal.ofReal_pos.mpr hh₁pos).ne' hunit'.symm
  obtain ⟨h, hh, hQh⟩ := hex
  have hhΛ : h ≤ Λ := hh.2.trans hh₁Λ
  refine ⟨Q, h, hh.1.le, hQc.mono (Icc_subset_Icc le_rfl hhΛ), hQ0, fun heq => hQh ?_, ?_, ?_⟩
  · change E.pt (E.val (Q h)) = E.pt q
    rw [heq]
  · intro t ht
    have hmem : t ∈ Icc (0 : ℝ) Λ := ⟨ht.1, ht.2.trans hhΛ⟩
    have hd : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have : h₁ ≤ δ₀ / 2 := min_le_left _ _
      linarith [ht.2, hh.2]
    have := hδ₀' hmem hd
    rw [Function.comp_apply, Function.comp_apply, hval0] at this
    exact this
  · rw [curveLength_of_hasUnitSpeedOn hunit ⟨le_rfl, hΛ.le⟩ ⟨hh.1.le, hhΛ⟩, sub_zero]
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hc'
    have : h₁ ≤ c' := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hh.2]

/-- The quarter ball around a test-band point lies in the working annulus. -/
theorem ball_subset_workingAnnulus {d : ℕ} {z q : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : q ∈ testBand z r) : Metric.ball q (r / 4) ⊆ workingAnnulus z r := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 := norm_sub_le_norm_sub_add_norm_sub x q z
  have h2 := norm_sub_le_norm_sub_add_norm_sub q x z
  rw [norm_sub_rev q x] at h2
  constructor <;> nlinarith [hq.1, hq.2]

/-- **(S) Literal mixed success with smaller constants implies the intrinsic test** for the true
local data. -/
theorem intrinsic_of_mixedSuccess {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (hvalE : Continuous E.val) (hEL : E.IsLength) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (K : ℕ → Set (Fin d → ℝ))
    (hKcov : ∀ S, IsCompact S → S ⊆ workingAnnulus z r → ∃ j, S ⊆ K j)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x y, dA x y = internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (heA : ∀ x y, eA x y = internalEDist (E.pt '' testBand z r) (E.pt x) (E.pt y))
    (heK : ∀ j x y, eKlim eK j x y = internalEDist (E.pt '' K j) (E.pt x) (E.pt y))
    {ε ε' A A' C : ℝ} (hε : ε' ≤ ε) (hA0 : 0 ≤ A') (hA : A' < A) (hC : 3 ≤ C)
    (h : MixedSuccess D E ε' A' C z r) : IntrinsicSuccess dA eA eK ε A C z r := by
  have hpathmem : ∀ (P : ArmCodeSpace d) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      armPath P u = P ⟨u, hu⟩ := by
    intro P u hu
    simp only [armPath, IccExtend_of_mem _ _ hu]
  refine ⟨fun P R hP hR => ?_, fun P hP => ?_⟩
  · obtain ⟨AD, hADd, hADc, hADlen, hPfin, hPpos⟩ := exists_rectArm_of_armOK D hr dA hdA P hP
    obtain ⟨AE, hAEd, hAEc, hAElen, hRfin, -⟩ := exists_rectArm_of_armOK E hr eA heA R hR
    obtain ⟨u, hu, v, hv, hcon⟩ := h.1 AD AE
    rw [hADd] at hu
    rw [hAEd] at hv
    obtain ⟨σ, a, b, hσ, hσa, hσb, hV, hlen⟩ := hcon
    obtain ⟨j, hj⟩ := exists_index_of_curve E hvalE K hKcov hσ.2 hV
    have hint := internalEDist_le_len E hσ.1 hσ.2 hj
    rw [hσa, hσb, hAEc, hADc, hpathmem R v hv, hpathmem P u hu, ← heK] at hint
    refine ⟨j, ⟨v, hv⟩, ⟨u, hu⟩, lt_of_le_of_lt (hint.trans hlen) ?_⟩
    rw [hADd, hAEd] at *
    exact cost_lt_of_reserve hε hA hA0 hAElen hRfin hADlen hPpos hPfin
  · obtain ⟨AD, hADd, hADc, hADlen, hPfin, hPpos⟩ := exists_rectArm_of_armOK D hr dA hdA P hP
    obtain ⟨q, hns, hqz, u, hu, hcon⟩ := h.2 AD
    rw [hADd] at hu
    have hpu : AD.curve u = P ⟨u, hu⟩ := by rw [hADc, hpathmem P u hu]
    have hcpos : 0 < ENNReal.ofReal A * armLen dA P :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hA0.trans_lt hA)).ne' hPpos
    have hcost : ENNReal.ofReal A' * D.len AD.curve 0 AD.duration <
        ENNReal.ofReal A * armLen dA P :=
      calc ENNReal.ofReal A' * D.len AD.curve 0 AD.duration
            ≤ ENNReal.ofReal A' * armLen dA P := mul_le_mul' le_rfl hADlen
        _ < ENNReal.ofReal A * armLen dA P :=
          by rw [mul_comm (ENNReal.ofReal A'), mul_comm (ENNReal.ofReal A)]
             exact ENNReal.mul_lt_mul_right hPpos hPfin
              ((ENNReal.ofReal_lt_ofReal_iff (hA0.trans_lt hA)).mpr hA)
    have hband : P ⟨u, hu⟩ ∈ testBand z r := hP.2 _
    by_cases hq : q = P ⟨u, hu⟩
    · -- the seed coincides with its contact: move it along a short path
      subst hq
      obtain ⟨Q, t, ht0, hQc, hQ0, hQt, hmaps, hlenQ⟩ :=
        exists_near_seed E hvalE hEL hns (by positivity : 0 < r / 4) hcpos
      have hsub : MapsTo (E.val ∘ Q) (Icc 0 t) (workingAnnulus z r) :=
        hmaps.mono_right (ball_subset_workingAnnulus hr hband)
      obtain ⟨j, hj⟩ := hKcov _ (isCompact_Icc.image_of_continuousOn
        (hvalE.comp_continuousOn hQc)) (image_subset_iff.mpr hsub)
      have hQK : MapsTo Q (Icc 0 t) (E.pt '' K j) := fun s hs =>
        ⟨E.val (Q s), hj (mem_image_of_mem _ hs), rfl⟩
      have hint := internalEDist_le_curveLength_of_mapsTo ht0 hQc hQK
      set q' := E.val (Q t) with hq'
      have hne : 0 < ‖q' - P ⟨u, hu⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
      have hq'ball : ‖q' - P ⟨u, hu⟩‖ < r / 4 := by
        have := hmaps ⟨ht0, le_rfl⟩
        rwa [Metric.mem_ball, dist_eq_norm] at this
      refine ⟨j, n, q', ?_, ⟨u, hu⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := norm_sub_le_norm_sub_add_norm_sub q' (P ⟨u, hu⟩) z
        have h2 := hband.2
        nlinarith
      · have hpen : sepPen n q' (P ⟨u, hu⟩) = 0 := (sepPen_eq_zero_iff n _ _).mpr hn.le
        rw [hpen, add_zero, heK, internalEDist_comm]
        have e0 : E.pt (P ⟨u, hu⟩) = Q 0 := hQ0.symm
        have et : E.pt q' = Q t := rfl
        rw [e0, et]
        exact lt_of_le_of_lt hint hlenQ
    · obtain ⟨σ, a, b, hσ, hσa, hσb, hV, hlen⟩ := hcon
      obtain ⟨j, hj⟩ := exists_index_of_curve E hvalE K hKcov hσ.2 hV
      have hint := internalEDist_le_len E hσ.1 hσ.2 hj
      rw [hσa, hσb, hpu, ← heK] at hint
      have hne : 0 < ‖q - P ⟨u, hu⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
      refine ⟨j, n, q, ?_, ⟨u, hu⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]; exact hqz
      · have hpen : sepPen n q (P ⟨u, hu⟩) = 0 := (sepPen_eq_zero_iff n _ _).mpr hn.le
        rw [hpen, add_zero]
        exact lt_of_le_of_lt (hint.trans hlen) hcost

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.exists_rectArm_of_armOK
#print axioms PositiveQMetric.Bridges.exists_near_seed
#print axioms PositiveQMetric.Bridges.intrinsic_of_mixedSuccess
