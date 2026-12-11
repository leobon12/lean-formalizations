import PositiveQMetric.S07.UpperPathwise
import PositiveQMetric.S07.EndpointEstimates
import PositiveQMetric.S07.BoundedGaps
import PositiveQMetric.S07.LogRates
import PositiveQMetric.S07.PointMoments
import PositiveQMetric.S03.MeshEvent
import PositiveQMetric.S03.MeshProbability
import PositiveQMetric.S04.B_17Arithmetic

/-!
# SV-07.11 helpers: upper labels, tails and exponent bookkeeping

Paper Lemma 7.3, text lines 1564–1612. The upper fine labels of SV-07.9
are the literal `meshGood` labels at threshold `r K B_j` with exterior
modification outside `B₂`; their marginal failure is bounded by Markov's
inequality at order `2p` and the uniform normalized edge moment of SV-07.7
(no independence between the incident edges is used). The remaining
lemmas are the real-variable bookkeeping of the moment assembly.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox)
open scoped ENNReal

namespace PositiveQMetric

/-- Markov at order `u` for the upper labels: each site fails with
probability at most `2d H_e / K^u`. -/
theorem upperLabel_marginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ) (F : Ω → C(Space d, ℝ)) (hF : Measurable F) {r : ℝ} (hr : 0 < r)
    {u He Bs K : ℝ} (hu : 0 < u) (hHe : 0 ≤ He) (hBs : 0 < Bs) (hK : 0 < K)
    (hedge : ∀ (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F ω) (obox (latPt r z) (2 * r))
        (latPt r z) (latPt r (DGZ.nbr z i neg))) ^ u ∂P) ≤ ENNReal.ofReal (He * (r * Bs) ^ u))
    (Wplus : Set (Space d)) (z : Zd d) :
    P (meshGood ξ F r (K * Bs) Wplus z)ᶜ ≤ ENNReal.ofReal (2 * d * (He / K ^ u)) := by
  have hthr : 0 < r * (K * Bs) := by positivity
  have hsub : (meshGood ξ F r (K * Bs) Wplus z)ᶜ ⊆
      ⋃ i : Fin d, ⋃ neg : Bool, {ω | r * (K * Bs) < lfppDistOn ξ (F ω)
        (obox (latPt r z) (2 * r)) (latPt r z) (latPt r (DGZ.nbr z i neg))} := by
    intro ω hω
    have hh : ∃ w, LAdj z w ∧ r * (K * Bs) < lfppDistOn ξ (F ω)
        (obox (latPt r z) (2 * r)) (latPt r z) (latPt r w) := by
      by_contra h
      apply hω
      right
      intro w hw
      exact le_of_not_gt (fun hlt => h ⟨w, hw, hlt⟩)
    obtain ⟨w, hw, hcost⟩ := hh
    obtain ⟨i, neg, rfl⟩ := DGZ.exists_eq_nbr hw
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨neg, hcost⟩⟩
  have hedge' (i : Fin d) (neg : Bool) :
      P {ω | r * (K * Bs) < lfppDistOn ξ (F ω) (obox (latPt r z) (2 * r))
        (latPt r z) (latPt r (DGZ.nbr z i neg))} ≤ ENNReal.ofReal (He / K ^ u) := by
    set c : Ω → ℝ := fun ω => lfppDistOn ξ (F ω) (obox (latPt r z) (2 * r))
        (latPt r z) (latPt r (DGZ.nbr z i neg)) with hc
    have hcm : Measurable c :=
      (measurable_lfppDistOn_continuousMap (DGZ.isOpen_obox _ _) ξ _ _).comp hF
    have hsub2 : {ω | r * (K * Bs) < c ω} ⊆
        {ω | ENNReal.ofReal ((r * (K * Bs)) ^ u) ≤ ENNReal.ofReal (c ω) ^ u} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      rw [ENNReal.ofReal_rpow_of_nonneg (hthr.le.trans hω.le) hu.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hthr.le hω.le hu.le)
    have hthrpos : ENNReal.ofReal ((r * (K * Bs)) ^ u) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hmk := meas_ge_le_lintegral_div (μ := P)
      ((hcm.ennreal_ofReal.pow_const u).aemeasurable) hthrpos ENNReal.ofReal_ne_top
    refine (measure_mono hsub2).trans (hmk.trans ?_)
    refine (ENNReal.div_le_div_right (hedge z i neg) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal (le_of_eq _)
    rw [Real.mul_rpow hr.le hBs.le, Real.mul_rpow hr.le (mul_pos hK hBs).le,
      Real.mul_rpow hK.le hBs.le]
    have h1 : 0 < r ^ u := Real.rpow_pos_of_pos hr u
    have h2 : 0 < Bs ^ u := Real.rpow_pos_of_pos hBs u
    have h3 : 0 < K ^ u := Real.rpow_pos_of_pos hK u
    field_simp
  calc P (meshGood ξ F r (K * Bs) Wplus z)ᶜ
      ≤ ∑ i : Fin d, ∑ neg : Bool, P {ω | r * (K * Bs) < lfppDistOn ξ (F ω)
        (obox (latPt r z) (2 * r)) (latPt r z) (latPt r (DGZ.nbr z i neg))} :=
      (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _))
    _ ≤ ∑ _i : Fin d, ∑ _neg : Bool, ENNReal.ofReal (He / K ^ u) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun neg _ => hedge' i neg
    _ = ENNReal.ofReal (2 * d * (He / K ^ u)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      ring

/-- `exp(A m - c m²/log(m+2))` is bounded uniformly in `m`. -/
theorem exp_linear_sub_quadratic_log_bounded (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ ∀ m : ℕ, Real.exp (A * m - c * (m : ℝ)^2 / Real.log (m + 2)) ≤ S := by
  have hs := summable_exp_linear_sub_quadratic_log A hc
  refine ⟨∑' m : ℕ, Real.exp (A * m - c * (m : ℝ)^2 / Real.log (m + 2)) + 1, ?_, ?_⟩
  · have h0 := hs.le_tsum 0 (fun k _ => (Real.exp_pos _).le)
    have h1 := Real.exp_pos (A * ((0:ℕ):ℝ) - c * ((0:ℕ):ℝ)^2 / Real.log (((0:ℕ):ℝ) + 2))
    linarith
  · intro m
    have := hs.le_tsum m (fun k _ => (Real.exp_pos _).le)
    linarith

/-- The Peierls weight of (3.4) has the same quadratic-over-logarithmic decay. -/
theorem meshTailWeight_le (d m : ℕ) :
    meshTailWeight d m ≤ Real.exp ((d * Real.log 2) * m -
      (Real.log 2)^2 * (m : ℝ)^2 / Real.log (m + 2)) := by
  unfold meshTailWeight
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (2:ℝ) ^ (d * m) = Real.exp ((d * Real.log 2) * m) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  rw [h2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hlogm : Real.log 2 ≤ Real.log (m + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log (m + 2) := hlog2.trans_le hlogm
  have hq : (Real.log 2)^2 * (m : ℝ)^2 / Real.log (m + 2) ≤ Real.log 2 * (1 + (m:ℝ))^2 := by
    rw [div_le_iff₀ hlogpos]
    have h1 : (m:ℝ)^2 ≤ (1 + m)^2 := by nlinarith
    calc (Real.log 2)^2 * (m:ℝ)^2 = Real.log 2 * (m:ℝ)^2 * Real.log 2 := by ring
      _ ≤ Real.log 2 * (1 + (m:ℝ))^2 * Real.log (m + 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hlog2.le) hlogm hlog2.le
        positivity
  nlinarith

/-- Corollary 6.3 for a fixed geometry gives an exponential upper bound on
the `p`-th moment at every slack `η > 0`. -/
theorem moment_upper_of_rate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → C(Space d, ℝ)} {ξ p Q : ℝ} (hp : 0 < p)
    {V : Set (Space d)} {x y : Space d}
    (hrate : S06PointMomentRateInput P Y ξ p Q V x y) {η : ℝ} (hη : 0 < η) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ n : ℕ,
      (∫ ω, (lfppDistOn ξ (Y n ω) V x y) ^ p ∂P) ≤
        Cs * Real.exp (p * ((-(1 - ξ * Q) * Real.log 2 + η) * n)) := by
  obtain ⟨Hc, hHc, haff⟩ := affine_upper_of_div_tendsto hrate.2 hη
  refine ⟨Real.exp (p * Hc), Real.exp_pos _, fun n => ?_⟩
  set I : ℝ := ∫ ω, (lfppDistOn ξ (Y n ω) V x y) ^ p ∂P with hI
  have hI0 : 0 ≤ I := integral_nonneg fun ω => Real.rpow_nonneg (lfppDistOn_nonneg _ _ _ _ _) _
  rcases hI0.lt_or_eq with hIpos | hIzero
  · have hroot : 0 < I ^ (1 / p) := Real.rpow_pos_of_pos hIpos _
    have hlog := haff n
    have hI : I = (I ^ (1 / p)) ^ p := by
      rw [← Real.rpow_mul hI0, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hI, ← Real.exp_log hroot, ← Real.exp_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hlog hp.le
    nlinarith
  · rw [← hIzero]; positivity

/-- Polynomial factors are absorbed by any positive exponential rate. -/
theorem poly_le_exp (a : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, (1 + (m : ℝ)) ^ a ≤ L * Real.exp (η * m) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨L, hL, hpoly⟩ := s04_polynomial_le_dyadic a (show 0 < η / Real.log 2 by positivity)
  refine ⟨L, hL, fun m => (hpoly m).trans (le_of_eq ?_)⟩
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 2
  field_simp

end PositiveQMetric

#print axioms PositiveQMetric.upperLabel_marginal
#print axioms PositiveQMetric.meshTailWeight_le
#print axioms PositiveQMetric.moment_upper_of_rate
