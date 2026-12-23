import NonposCharge.Proofs.S15Exp
import NonposCharge.Proofs.S15ShfMol

/-!
# Lemma 15.7 (`lem:exp5`): the charge does not depend on the kernel

`F(g) = D_{g * φ_ε}(C_1,S_2)` is a measurable function of the distribution `g`, and `h`, `h'` have the same law. By Lemmas 15.3, 15.4 and 15.6,
`F(h) = ε^{χ_K + o(1)}` and `F(h') = ε^{χ_{K'} + o(1)}` with probability near one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S15Ker

variable {d : ℕ}

/-- `D_f(A,B)` is a measurable function of the continuous function `f`. -/
theorem measurable_setDist_plDist (ξ : ℝ) (A B : Set (Space d)) :
    Measurable fun f : C(Space d, ℝ) => setDist (fun p => plDist ξ f p.1 p.2) A B := by
  obtain ⟨t, hts, htc, hst⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (A ×ˢ B)).exists_countable_dense_subset
  have h : ∀ f : C(Space d, ℝ), setDist (fun p => plDist ξ f p.1 p.2) A B = ⨅ p ∈ t, plDist ξ f p.1 p.2 := fun f => by
    rw [setDist_eq_iInf_prod]
    refine le_antisymm (le_iInf₂ fun p hp => iInf₂_le p (hts hp)) (le_iInf₂ fun p hp => ?_)
    have hcl : IsClosed {q : Space d × Space d | ⨅ p ∈ t, plDist ξ f p.1 p.2 ≤ plDist ξ f q.1 q.2} :=
      isClosed_le continuous_const (continuous_plDist ξ f.continuous)
    have hsub : t ⊆ {q : Space d × Space d | ⨅ p ∈ t, plDist ξ f p.1 p.2 ≤ plDist ξ f q.1 q.2} :=
      fun q hq => iInf₂_le (f := fun (p : Space d × Space d) (_ : p ∈ t) => plDist ξ f p.1 p.2) q hq
    exact closure_minimal hsub hcl (hst hp)
  simp only [h]
  refine Measurable.biInf t htc fun p _ => ?_
  simp only [fun f : C(Space d, ℝ) => plDist_eq_ofReal ξ f.continuous p.1 p.2]
  exact (HigherDimLFPP.measurable_lfppDistOn_continuousMap isOpen_univ ξ p.1 p.2).ennreal_ofReal

/-- The crossings of `f` and `g` differ at most by the factor `e^{ξ m}`, if `|f - g| ≤ m` on `C_b`. -/
theorem crossT_le_of_abs_le {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : C(Space d, ℝ)} {a b m : ℝ} (hab : a < b) (h : ∀ x ∈ cbox (0 : Space d) b, |f x - g x| ≤ m) :
    crossT (fun p => plDist ξ f p.1 p.2) a b ≤ ENNReal.ofReal (Real.exp (ξ * m)) * crossT (fun p => plDist ξ g p.1 p.2) a b := by
  rw [crossT_plDist_eq_shell ξ f.continuous hab, crossT_plDist_eq_shell ξ g.continuous hab]
  exact weightedSetDistanceIn_le_of_abs_le hξ (fun x hx => h x hx.1) _ _

/-- `A √(t+1) ≤ c t` for large `t`. -/
theorem sqrt_le_mul {A c t : ℝ} (hc : 0 < c) (h1 : 1 ≤ t) (h2 : 2 * A ^ 2 / c ^ 2 ≤ t) : A * √(t + 1) ≤ c * t := by
  rw [div_le_iff₀ (by positivity)] at h2
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ t), mul_nonneg (sq_nonneg A) (sub_nonneg.2 h1)]

/-- A mollifier: the library's `bumpTest 0 0` (as `PositiveQMetric.s07Mollifier`, whose file is not imported). -/
def mollifier₀ (d : ℕ) : Mollifier d :=
  ⟨bumpTest 0 0, fun x => bumpTest_nonneg 0 0 x, fun x y hxy => by
      rw [bumpTest_apply, bumpTest_apply]
      congr 1
      apply radialProfile_eq_of_norm_eq
      rw [sub_zero, sub_zero, norm_smul, norm_smul, hxy],
    integral_bumpTest 0 0⟩

variable [NeZero d] {K : NoiseKernel d}

/-- Lemma 15.4 for the crossing `(C_a,S_b)`. -/
theorem crossT_upper_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => P {ω | ENNReal.ofReal (ε ^ (chi K ξ - δ)) < crossT (S.distE pin ξ ε ω) a b}) (𝓝[>] 0) (𝓝 0) := by
  have hint : (interior (cbox (0 : Space d) a)).Nonempty :=
    ⟨0, interior_maximal (HigherDimLFPP.DGZ.obox_subset_cbox 0 a) (HigherDimLFPP.DGZ.isOpen_obox 0 a) fun i => by simpa using ha⟩
  have hext : (interior (cbox (0 : Space d) b)ᶜ).Nonempty := by
    rw [(HigherDimLFPP.DGZ.isClosed_cbox 0 b).isOpen_compl.interior_eq]
    obtain ⟨y, hy⟩ := HigherDimLQGMetric.DGZ.lsph_nonempty (by omega : 0 < d) (0 : Space d) (show 0 ≤ b + 1 by linarith)
    exact ⟨y, fun h => hy.2 fun i => (h i).trans_lt (by linarith)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (setDist_upper_exponent hd hξ S pin hint hext hδ) (fun _ => zero_le) fun ε => ?_
  refine measure_mono (ofPred_subset_ofPred.2 fun ω hω => hω.trans_le ?_)
  exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => crossT_plDist_le hd ξ (S.hcut pin ε ω) ha hab hx hy

/-- `F(g) = D_{g * φ_ε}(C_1,S_2)`, `ε = 2^{-t}`. -/
def mollCross (φ : Mollifier d) (ξ : ℝ) (t : ℝ≥0) (g : Distribution d) : ℝ≥0∞ :=
  crossT (fun p => plDist ξ (mollifiedField φ (dyadicScale t) g) p.1 p.2) 1 2

omit [NeZero d] in
theorem measurable_mollCross (φ : Mollifier d) (ξ : ℝ) (t : ℝ≥0) : Measurable (mollCross φ ξ t) :=
  (measurable_setDist_plDist ξ (cbox 0 1) (lsph 0 2)).comp (measurable_mollifiedField φ (dyadicScale t))

/-- With probability near one `F(h)` and `D_{h_t}(C_1,S_2)` differ at most by the factor `ε^{-δ}`. -/
theorem mollCross_compare (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (φ : Mollifier d) {δ : ℝ} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0, P {ω | ¬ (mollCross φ ξ (cutT ε) (S.h ω) ≤ ENNReal.ofReal (ε ^ (-δ)) * crossT (S.distE .sphere ξ ε ω) 1 2 ∧
      crossT (S.distE .sphere ξ ε ω) 1 2 ≤ ENNReal.ofReal (ε ^ (-δ)) * mollCross φ ξ (cutT ε) (S.h ω))} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, hP⟩ := cutoff_mollification hd S φ (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) 2) hη
  have hc : 0 < δ * Real.log 2 := mul_pos hδ (Real.log_pos one_lt_two)
  filter_upwards [Ioo_mem_nhdsGT one_pos, tendsto_cutT.eventually_ge_atTop 1, tendsto_cutT.eventually_ge_atTop (2 * (ξ * C) ^ 2 / (δ * Real.log 2) ^ 2)] with ε hε h1 h2
  have hnum := sqrt_le_mul hc h1 h2
  have hexp : ENNReal.ofReal (Real.exp (ξ * (C * √((cutT ε : ℝ) + 1)))) ≤ ENNReal.ofReal (ε ^ (-δ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [rpow_eq_cutT hε.1 hε.2.le, Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by linarith)
  refine (measure_mono fun ω hω => ?_).trans (hP (cutT ε))
  by_contra hno
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
  refine hω ⟨(crossT_le_of_abs_le hξ.le one_lt_two fun x hx => ?_).trans (mul_le_mul_left hexp _),
    (crossT_le_of_abs_le hξ.le one_lt_two fun x hx => ?_).trans (mul_le_mul_left hexp _)⟩
  · rw [abs_sub_comm]; exact hno x hx
  · exact hno x hx

/-- `F(h) = ε^{χ + o(1)}` in probability. -/
theorem mollCross_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (φ : Mollifier d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, P {ω | mollCross φ ξ (cutT ε) (S.h ω) < ENNReal.ofReal (ε ^ (chi K ξ + δ))} < 2⁻¹ ∧
      P {ω | ENNReal.ofReal (ε ^ (chi K ξ - δ)) < mollCross φ ξ (cutT ε) (S.h ω)} < 2⁻¹ := by
  have hd0 : 0 < d := by omega
  have hq : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.2 (by norm_num)
  have hsum : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 2⁻¹ := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hlow := setDist_lower_exponent hd hξ S .sphere (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) 1) (isCompact_lsph 0 2) (cbox_nonempty zero_le_one)
    (lsph_nonempty hd0 zero_le_two) (disjoint_cbox_lsph one_lt_two) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT one_pos, mollCross_compare hd hξ S φ (half_pos hδ) (show (0 : ℝ) < 1 / 4 by norm_num), hlow.eventually_lt_const hq,
    (crossT_upper_exponent hd hξ S .sphere one_pos one_lt_two (half_pos hδ)).eventually_lt_const hq] with ε hε h1 h2 h3
  have hpos : ∀ s : ℝ, 0 < ε ^ s := Real.rpow_pos_of_pos hε.1
  have hE0 : ENNReal.ofReal (ε ^ (-(δ / 2))) ≠ 0 := (ENNReal.ofReal_pos.2 (hpos _)).ne'
  have hmul : ∀ s : ℝ, ENNReal.ofReal (ε ^ (-(δ / 2))) * ENNReal.ofReal (ε ^ s) = ENNReal.ofReal (ε ^ (s - δ / 2)) := fun s => by
    rw [← ENNReal.ofReal_mul (hpos _).le, ← Real.rpow_add hε.1]; congr 2; ring
  constructor
  · refine lt_of_le_of_lt ((measure_mono ?_).trans (measure_union_le _ _)) (hsum ▸ ENNReal.add_lt_add_of_le_of_lt (h1.trans_lt ENNReal.ofReal_lt_top).ne h1 h2)
    intro ω hω
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨-, h4⟩ := not_not.1 hno.1
    refine hno.2 (h4.trans_lt ?_)
    have h5 := ENNReal.mul_lt_mul_right hE0 ENNReal.ofReal_ne_top (hω : _ < _)
    rwa [hmul, show chi K ξ + δ - δ / 2 = chi K ξ + δ / 2 by ring] at h5
  · refine lt_of_le_of_lt ((measure_mono ?_).trans (measure_union_le _ _)) (hsum ▸ ENNReal.add_lt_add_of_le_of_lt (h1.trans_lt ENNReal.ofReal_lt_top).ne h1 h3)
    intro ω hω
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨h4, -⟩ := not_not.1 hno.1
    refine absurd (hω : _ < _) (not_lt.2 (h4.trans ?_))
    refine (mul_le_mul_right (not_lt.1 hno.2) _).trans (le_of_eq ?_)
    rw [hmul, show chi K ξ - δ / 2 - δ / 2 = chi K ξ - δ by ring]

/-- One inequality between the exponents of two kernels. -/
theorem chi_le_chi (hd : 3 ≤ d) (K K' : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : chi K' ξ ≤ chi K ξ := by
  obtain ⟨Ω, _, P, ⟨S⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  obtain ⟨Ω', _, P', ⟨S'⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K'
  have := S.isProbabilityMeasure
  let φ : Mollifier d := mollifier₀ d
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, h1, h2⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and ((mollCross_exponent hd hξ S φ (half_pos hδ)).and (mollCross_exponent hd hξ S' φ (half_pos hδ)))).exists
  have hF := measurable_mollCross φ ξ (cutT ε)
  have hlaw : P.map S.h = P'.map S'.h := Setup.map_hp_eq hd S S' .sphere
  have hm : Measurable S.h := S.measurable_hp .sphere
  have hm' : Measurable S'.h := S'.measurable_hp .sphere
  have h3 : P {ω | ENNReal.ofReal (ε ^ (chi K' ξ - δ / 2)) < mollCross φ ξ (cutT ε) (S.h ω)} < 2⁻¹ := by
    have hs : MeasurableSet {g | ENNReal.ofReal (ε ^ (chi K' ξ - δ / 2)) < mollCross φ ξ (cutT ε) g} := measurableSet_lt measurable_const hF
    have e := congrArg (fun μ => μ {g | ENNReal.ofReal (ε ^ (chi K' ξ - δ / 2)) < mollCross φ ξ (cutT ε) g}) hlaw
    simp only [Measure.map_apply hm hs, Measure.map_apply hm' hs] at e
    exact e.trans_lt h2.2
  by_contra hlt
  rw [not_le] at hlt
  have h4 : ENNReal.ofReal (ε ^ (chi K' ξ - δ / 2)) < ENNReal.ofReal (ε ^ (chi K ξ + δ / 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε.1 _)).2 (Real.rpow_lt_rpow_of_exponent_gt hε.1 hε.2 (by linarith))
  have h5 : (univ : Set Ω) ⊆ {ω | mollCross φ ξ (cutT ε) (S.h ω) < ENNReal.ofReal (ε ^ (chi K ξ + δ / 2))} ∪
      {ω | ENNReal.ofReal (ε ^ (chi K' ξ - δ / 2)) < mollCross φ ξ (cutT ε) (S.h ω)} := fun ω _ =>
    (lt_or_ge (mollCross φ ξ (cutT ε) (S.h ω)) (ENNReal.ofReal (ε ^ (chi K ξ + δ / 2)))).imp id fun h => h4.trans_le h
  have h6 := ((measure_mono h5).trans (measure_union_le _ _)).trans_lt (ENNReal.add_lt_add h1.1 h3)
  rw [measure_univ, ENNReal.inv_two_add_inv_two] at h6
  exact lt_irrefl _ h6

end S15Ker

/-- **Lemma 15.7** (`lem:exp5`): the charge does not depend on the kernel. -/
theorem charge_kernel {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K K' : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : charge K' ξ = charge K ξ := by
  have h : 1 - ξ * charge K' ξ = 1 - ξ * charge K ξ := le_antisymm (S15Ker.chi_le_chi hd K K' hξ) (S15Ker.chi_le_chi hd K' K hξ)
  exact mul_left_cancel₀ hξ.ne' (by linarith)

end NonposCharge.Proofs
