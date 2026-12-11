import PositiveQMetric.Bridges.IndepIntrinsicSuperset

/-!
# INDEP-1: the sandwich (I)/(S) with inequality-form local data

`mixedSuccess_of_intrinsic` and `intrinsic_of_mixedSuccess` assume that the decoded local data are
*equal* to the constrained metrics on the closed test band and on compact sets `K_j`. What an
enhanced limit identifies are internal metrics on **open** rational polycubes at rational points
(Proposition 12.11 / SV-12.4, `ae_code`). Their lower envelopes agree with the open-set internal
metrics, which are only *comparable* with the closed-set ones. The sandwich needs only these
comparisons:

* (I') `mixedSuccess_of_intrinsic'`: `dA ≤ D[A]`, `eA ≤ E[A]` on the band, and
  `E^{W_j} ≤ eKlim eK j` for open sets `W_j` inside the working annulus;
* (S') `intrinsic_of_mixedSuccess'`: `D ≤ dA`, `E ≤ eA` on the band, and `eKlim eK j ≤ E[K_j]` on
  `K_j`, for a compact exhaustion `K_j` of the working annulus.

For instance `dA = D^{U}` with `A ⊆ U` open and `eKlim eK j = E^{U_j}` on `K_j × K_j` (`⊤`
elsewhere), with `K_j ⊆ U_j ⊆` the working annulus, satisfy all of them.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

variable {d : ℕ}

theorem armPath_mem_band {δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {z : Fin d → ℝ} {r : ℝ}
    {P : ArmCodeSpace d} (hP : ArmOK δ z r P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    armPath P s ∈ testBand z r := by
  simp only [armPath, IccExtend_of_mem _ _ hs]
  exact hP.2 _

/-- Smaller arm metrics accept more arms and give shorter lengths. -/
theorem armOK_mono {δ δ' : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {z : Fin d → ℝ} {r : ℝ}
    (hle : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, δ x y ≤ δ' x y) {P : ArmCodeSpace d}
    (hP : ArmOK δ' z r P) : ArmOK δ z r P ∧ armLen δ P ≤ armLen δ' P := by
  obtain ⟨⟨hin, hout, N, hN⟩, hband⟩ := hP
  have hP' : ArmOK δ' z r P := ⟨⟨hin, hout, N, hN⟩, hband⟩
  refine ⟨⟨⟨hin, hout, N, fun s hs t ht => (hle _ (armPath_mem_band hP' hs) _
    (armPath_mem_band hP' ht)).trans (hN s hs t ht)⟩, hband⟩, ?_⟩
  exact HigherDimLQGMetric.curveLengthWith_mono fun u v hu huv hv =>
    hle _ (armPath_mem_band hP' ⟨hu, huv.trans hv⟩) _ (armPath_mem_band hP' ⟨hu.trans huv, hv⟩)

/-- Coding an arm, for any arm metric below the true constrained band metric. -/
theorem exists_armCode_of_rectArm' (D : ExtMetric (Fin d → ℝ)) (hval : Continuous D.val)
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hδ : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      δ x y ≤ internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (AD : RectArm D z r) :
    ∃ P : ArmCodeSpace d, ArmOK δ z r P ∧ armLen δ P ≤ D.len AD.curve 0 AD.duration ∧
      ∀ u, ∃ t ∈ Icc (0 : ℝ) AD.duration, P u = AD.curve t := by
  obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm D hval hr
    (fun x y => internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y)) (fun _ _ => rfl) AD
  obtain ⟨hP', hlen⟩ := armOK_mono hδ hP
  exact ⟨P, hP', hlen.trans hPlen, hPv⟩

/-- **(I') The intrinsic test implies literal mixed success**, inequality form. -/
theorem mixedSuccess_of_intrinsic' (D E : ExtMetric (Fin d → ℝ))
    (hvalD : Continuous D.val) (hvalE : Continuous E.val) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (W : ℕ → Set (Fin d → ℝ)) (hWV : ∀ j, W j ⊆ workingAnnulus z r)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      dA x y ≤ internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (heA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      eA x y ≤ internalEDist (E.pt '' testBand z r) (E.pt x) (E.pt y))
    (heK : ∀ j x y, internalEDist (E.pt '' W j) (E.pt x) (E.pt y) ≤ eKlim eK j x y)
    {ε A C : ℝ} (h : IntrinsicSuccess dA eA eK ε A C z r) : MixedSuccess D E ε A C z r := by
  refine ⟨fun AD AE => ?_, fun AD => ?_⟩
  · obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm' D hvalD hr dA hdA AD
    obtain ⟨R, hR, hRlen, hRv⟩ := exists_armCode_of_rectArm' E hvalE hr eA heA AE
    obtain ⟨j, t, u, hlt⟩ := h.1 P R hP hR
    obtain ⟨v', hv', hRt⟩ := hRv t
    obtain ⟨u', hu', hPu⟩ := hPv u
    refine ⟨u', hu', v', hv', ?_⟩
    have hlt' := (heK j (R t) (P u)).trans_lt hlt
    rw [hRt, hPu] at hlt'
    refine (actualConnector_of_internalEDist_lt E (hWV j) hlt').mono_cost ?_
    exact add_le_add (mul_le_mul' le_rfl hRlen) (mul_le_mul' le_rfl hPlen)
  · obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm' D hvalD hr dA hdA AD
    obtain ⟨j, n, q, hq, u, hlt⟩ := h.2 P hP
    obtain ⟨u', hu', hPu⟩ := hPv u
    have hpen : sepPen n q (P u) = 0 := by
      by_contra hne
      have htop : sepPen n q (P u) = ⊤ := by
        unfold sepPen at hne ⊢
        split_ifs at hne ⊢ with hc
        · rfl
        · exact absurd rfl hne
      rw [htop, add_top] at hlt
      exact not_top_lt hlt
    have hsep := (sepPen_eq_zero_iff n q (P u)).mp hpen
    have hne : q ≠ P u := by
      intro heq
      rw [heq, sub_self, norm_zero] at hsep
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hpen, add_zero] at hlt
    have hlt' := (heK j q (P u)).trans_lt hlt
    have hcost : ENNReal.ofReal A * armLen dA P ≤ ENNReal.ofReal A * D.len AD.curve 0 AD.duration :=
      mul_le_mul' le_rfl hPlen
    have hfin : ENNReal.ofReal A * D.len AD.curve 0 AD.duration < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top AD.finite_length
    refine ⟨q, ⟨P u, hne.symm, ?_⟩, ?_, u', hu', ?_⟩
    · exact lt_of_le_of_lt (edist_le_internalEDist _ (E.pt q) (E.pt (P u)))
        ((hlt'.trans_le hcost).trans hfin)
    · have := Metric.mem_closedBall.mp hq
      rwa [dist_eq_norm] at this
    · rw [← hPu]
      exact (actualConnector_of_internalEDist_lt E (hWV j) hlt').mono_cost hcost

/-- A coded arm is an actual arm, for any arm metric above the true metric on the band. -/
theorem exists_rectArm_of_armOK' (D : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hle : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, D (x, y) ≤ δ x y)
    (P : ArmCodeSpace d) (hP : ArmOK δ z r P) :
    ∃ AD : RectArm D z r, AD.duration = 1 ∧ AD.curve = armPath P ∧
      D.len AD.curve 0 AD.duration ≤ armLen δ P ∧ armLen δ P ≠ ⊤ ∧ armLen δ P ≠ 0 := by
  have hPb : ∀ s ∈ Icc (0 : ℝ) 1, armPath P s ∈ testBand z r := fun s hs => armPath_mem_band hP hs
  obtain ⟨⟨hin, hout, N, hN⟩, hband⟩ := hP
  have hpath0 : armPath P 0 = P 0 := by
    simp only [armPath, IccExtend_of_mem _ _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)]
    rfl
  have hpath1 : armPath P 1 = P 1 := by
    simp only [armPath, IccExtend_of_mem _ _ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)]
    rfl
  have hlip : LipschitzOnWith N (D.pt ∘ armPath P) (Icc 0 1) := by
    intro s hs t ht
    change D (armPath P s, armPath P t) ≤ (N : ℝ≥0∞) * edist s t
    refine (hle _ (hPb s hs) _ (hPb t ht)).trans ((hN s hs t ht).trans_eq ?_)
    rw [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg N), ENNReal.ofReal_coe_nnreal]
    norm_cast
  have hlen_le : armLen δ P ≤ ENNReal.ofReal ((N : ℝ) * (1 - 0)) :=
    Appendix.MetricSpeedBound.curveLength_le hN
  have hfin : armLen δ P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen_le
  have hDlen : D.len (armPath P) 0 1 ≤ armLen δ P := by
    rw [S14.len_eq_curveLengthWith]
    exact HigherDimLQGMetric.curveLengthWith_mono fun u v hu huv hv =>
      hle _ (hPb u ⟨hu, huv.trans hv⟩) _ (hPb v ⟨hu.trans huv, hv⟩)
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
    exact (h2.trans_le ((hle _ (hPb 0 ⟨le_rfl, zero_le_one⟩) _
      (hPb 1 ⟨zero_le_one, le_rfl⟩)).trans h1)).ne'
  refine ⟨{ duration := 1
            duration_pos := one_pos
            curve := armPath P
            metric_curve := ⟨zero_le_one, hlip.continuousOn⟩
            euclidean_continuous := P.continuous.Icc_extend'.continuousOn
            contained := fun t ht => hPb t ht
            inner := by rw [hpath0]; exact hin
            outer := by rw [hpath1]; exact hout
            finite_length := lt_of_le_of_lt hDlen (lt_top_iff_ne_top.mpr hfin) },
    rfl, rfl, hDlen, hfin, hpos⟩

/-- **(S') Literal mixed success with smaller constants implies the intrinsic test**,
inequality form. -/
theorem intrinsic_of_mixedSuccess' (D E : ExtMetric (Fin d → ℝ))
    (hvalE : Continuous E.val) (hEL : E.IsLength) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (K : ℕ → Set (Fin d → ℝ))
    (hKcov : ∀ S, IsCompact S → S ⊆ workingAnnulus z r → ∃ j, S ⊆ K j)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, D (x, y) ≤ dA x y)
    (heA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, E (x, y) ≤ eA x y)
    (heK : ∀ j, ∀ x ∈ K j, ∀ y ∈ K j,
      eKlim eK j x y ≤ internalEDist (E.pt '' K j) (E.pt x) (E.pt y))
    {ε ε' A A' C : ℝ} (hε : ε' ≤ ε) (hA0 : 0 ≤ A') (hA : A' < A) (hC : 3 ≤ C)
    (h : MixedSuccess D E ε' A' C z r) : IntrinsicSuccess dA eA eK ε A C z r := by
  have hpathmem : ∀ (P : ArmCodeSpace d) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      armPath P u = P ⟨u, hu⟩ := by
    intro P u hu
    simp only [armPath, IccExtend_of_mem _ _ hu]
  refine ⟨fun P R hP hR => ?_, fun P hP => ?_⟩
  · obtain ⟨AD, hADd, hADc, hADlen, hPfin, hPpos⟩ := exists_rectArm_of_armOK' D hr dA hdA P hP
    obtain ⟨AE, hAEd, hAEc, hAElen, hRfin, -⟩ := exists_rectArm_of_armOK' E hr eA heA R hR
    obtain ⟨u, hu, v, hv, hcon⟩ := h.1 AD AE
    rw [hADd] at hu
    rw [hAEd] at hv
    obtain ⟨σ, a, b, hσ, hσa, hσb, hV, hlen⟩ := hcon
    obtain ⟨j, hj⟩ := exists_index_of_curve E hvalE K hKcov hσ.2 hV
    have hint := internalEDist_le_len E hσ.1 hσ.2 hj
    have haK : σ a ∈ K j := hj ⟨le_rfl, hσ.1⟩
    have hbK : σ b ∈ K j := hj ⟨hσ.1, le_rfl⟩
    have hint' := (heK j _ haK _ hbK).trans hint
    rw [hσa, hσb, hAEc, hADc, hpathmem R v hv, hpathmem P u hu] at hint'
    refine ⟨j, ⟨v, hv⟩, ⟨u, hu⟩, lt_of_le_of_lt (hint'.trans hlen) ?_⟩
    rw [hADd, hAEd] at *
    exact cost_lt_of_reserve hε hA hA0 hAElen hRfin hADlen hPpos hPfin
  · obtain ⟨AD, hADd, hADc, hADlen, hPfin, hPpos⟩ := exists_rectArm_of_armOK' D hr dA hdA P hP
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
    · subst hq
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
      have hq'K : q' ∈ K j := hj (mem_image_of_mem _ ⟨ht0, le_rfl⟩)
      have hqK : E.val (Q 0) ∈ K j := hj (mem_image_of_mem _ ⟨le_rfl, ht0⟩)
      have hQ0v : E.val (Q 0) = P ⟨u, hu⟩ := by rw [hQ0]; rfl
      rw [hQ0v] at hqK
      have hne : 0 < ‖q' - P ⟨u, hu⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
      refine ⟨j, n, q', ?_, ⟨u, hu⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hq'ball : ‖q' - P ⟨u, hu⟩‖ < r / 4 := by
          have := hmaps ⟨ht0, le_rfl⟩
          rwa [Metric.mem_ball, dist_eq_norm] at this
        have h1 := norm_sub_le_norm_sub_add_norm_sub q' (P ⟨u, hu⟩) z
        have h2 := hband.2
        nlinarith
      · have hpen : sepPen n q' (P ⟨u, hu⟩) = 0 := (sepPen_eq_zero_iff n _ _).mpr hn.le
        rw [hpen, add_zero]
        refine lt_of_le_of_lt (heK j _ hq'K _ hqK) ?_
        rw [internalEDist_comm]
        have e0 : E.pt (P ⟨u, hu⟩) = Q 0 := hQ0.symm
        have et : E.pt q' = Q t := rfl
        rw [e0, et]
        exact lt_of_le_of_lt hint hlenQ
    · obtain ⟨σ, a, b, hσ, hσa, hσb, hV, hlen⟩ := hcon
      obtain ⟨j, hj⟩ := exists_index_of_curve E hvalE K hKcov hσ.2 hV
      have hint := internalEDist_le_len E hσ.1 hσ.2 hj
      have haK : σ a ∈ K j := hj ⟨le_rfl, hσ.1⟩
      have hbK : σ b ∈ K j := hj ⟨hσ.1, le_rfl⟩
      have hint' := (heK j _ haK _ hbK).trans hint
      rw [hσa, hσb, hpu] at hint'
      have hne : 0 < ‖q - P ⟨u, hu⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
      refine ⟨j, n, q, ?_, ⟨u, hu⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]; exact hqz
      · have hpen : sepPen n q (P ⟨u, hu⟩) = 0 := (sepPen_eq_zero_iff n _ _).mpr hn.le
        rw [hpen, add_zero]
        exact lt_of_le_of_lt (hint'.trans hlen) hcost

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.armOK_mono
#print axioms PositiveQMetric.Bridges.mixedSuccess_of_intrinsic'
#print axioms PositiveQMetric.Bridges.intrinsic_of_mixedSuccess'
