import AlmostSureLFPP.ExqCouple
import AlmostSureLFPP.ExqMain
import SupercriticalLQGUniqueness.B2.Final.Assembly3

/-!
# Step D3, `d = 2`, part 1: a power bound for the cost at an exact point

* `sphere_small`: `|h_r(z)| ≤ A log(1/r)` with probability near one for small `r`, uniformly for `z` in a ball.
* `point_bound`: for `h ∗ ϱ_ε`, `D(0, e₁/2; (-1,1)²) ≤ ε^{1-ψq-η}` with probability near one. From the tightness of the point distances for the heat kernel (`DG20Section4`) and the comparison `Exq.sup_tail`, which costs `e^{C√n}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF sphereAvg)
open LQGMetric (heatMollify)
open LQGMetric.DDDF (crossLenIn)
open SupercriticalLQGUniqueness
open scoped ENNReal

namespace AlmostSureLFPP.Pdi

theorem sphere_small {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {A ζ : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (R : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : Space d, ‖z‖ ≤ R → P {ω | A * -Real.log r < |sphereAvg (h ω) r z|} ≤ ENNReal.ofReal ζ := by
  set V := |ConformalDimension.Chaos.sphVarConst d R| + 1 with hV
  have hV0 : 0 < V := by positivity
  have hlim : Tendsto (fun L : ℝ => 2 * Real.exp (-(A ^ 2 / 4) * L)) atTop (𝓝 (2 * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity))
  rw [mul_zero] at hlim
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hζ))
  refine ⟨Real.exp (-max (max L₀ V) 1), Real.exp_pos _, Real.exp_le_one_iff.2 (by have := le_max_right (max L₀ V) 1; linarith), fun r hr hr0 z hz => ?_⟩
  have h1 : max (max L₀ V) 1 ≤ -Real.log r := by
    have := Real.log_le_log hr hr0
    rw [Real.log_exp] at this; linarith
  set L := -Real.log r with hL
  have hL1 : L₀ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans h1
  have hL2 : V ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans h1
  have hr1 : r ≤ 1 := hr0.trans (Real.exp_le_one_iff.2 (by have := le_max_right (max L₀ V) 1; linarith))
  have hL3 : 0 < L := hV0.trans_le hL2
  have hvar := ConformalDimension.Chaos.variance_sphereAvg_le hd hh hr hr1 hz
  have hlaw := ConformalDimension.Chaos.hasLaw_sphereAvg hd hh hr z
  have ht := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw (by positivity : 0 < 2 * L)
    ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (hvar.trans (by have := le_abs_self (ConformalDimension.Chaos.sphVarConst d R); linarith))) (by positivity : 0 ≤ A * L)
  refine (measure_mono fun ω hω => ?_).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (ht.trans (le_trans (le_of_eq ?_) (hL₀ L hL1).le))))
  · exact le_of_lt (show A * L < _ from hω)
  · congr 2; field_simp; ring

/-- the distance in `ℝ²` against the distance in `ℂ` -/
theorem wdi_le_crossLenIn {ξ m : ℝ} {g : Space 2 → ℝ} {φ : ℂ → ℝ} {U : Set (Space 2)} (hξ : 0 ≤ ξ) (hm : ∀ x ∈ U, |g x - φ (Exq.iso.symm x)| ≤ m) (x y : Space 2) :
    weightedDistanceIn ξ g U x y ≤ ENNReal.ofReal (Real.exp (ξ * m)) * crossLenIn ξ φ (Exq.iso.symm '' U) {Exq.iso.symm x} {Exq.iso.symm y} := by
  have h0 : ENNReal.ofReal (Real.exp (ξ * m)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have e1 : ∀ x, Exq.aff 0 1 x = Exq.iso.symm x := fun x => by simp [Exq.aff]
  have e2 : ∀ z, Exq.affInv 0 1 z = Exq.iso z := fun z => by simp [Exq.affInv]
  unfold crossLenIn
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => le_iInf fun ⟨P, hP, hPU⟩ => ?_
  obtain rfl := mem_singleton_iff.1 hz
  obtain rfl := mem_singleton_iff.1 hw
  have hQ := Exq.isPiecewiseC1Path_affInv 0 1 hP
  simp only [e2, Exq.iso.apply_symm_apply] at hQ
  have hPU' : MapsTo (fun u => Exq.iso (P u)) (Icc 0 1) U := fun t ht => by
    obtain ⟨u, hu, e⟩ := hPU t ht
    change Exq.iso (P t) ∈ U
    rw [← e, Exq.iso.apply_symm_apply]; exact hu
  have h1 : weightedDistanceIn ξ g U x y ≤ weightedLength ξ g (fun u => Exq.iso (P u)) := iInf_le_of_le ⟨_, hQ, hPU'⟩ le_rfl
  have h2 := Exq.lfppLen_aff ξ φ 0 one_pos (fun u => Exq.iso (P u))
  simp only [e1, Exq.iso.symm_apply_apply, ENNReal.ofReal_one, one_mul] at h2
  have h3 : weightedLength ξ g (fun u => Exq.iso (P u)) ≤ ENNReal.ofReal (Real.exp (ξ * m)) * weightedLength ξ (fun x => φ (Exq.iso.symm x)) (fun u => Exq.iso (P u)) :=
    NonposCharge.Proofs.weightedLength_le_of_abs_le (U := U) hξ hm hPU'
  exact (h1.trans h3).trans (le_of_eq (by rw [h2]))

/-- the heat normalizers are bounded by a power -/
theorem exists_normalizer {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) {X : Ioi (0 : ℝ) → Distribution 2 → C(ℂ, ℝ)} (hX : ∀ ε, IsHeatSmoothing (normLGFLaw 2) Exq.pin ε (X ε)) :
    ∃ m : Ioi (0 : ℝ) → Ioi (0 : ℝ), (∀ ε, IsLFPPNormalizer ⟨ψ, hψ⟩ ε (m ε)) ∧ ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ε : Ioi (0 : ℝ), (ε : ℝ) < δ₀ → (m ε : ℝ) ≤ (ε : ℝ) ^ (1 - ψ * q - η) := by
  choose m hm _ using fun ε => existsUnique_isLFPPNormalizer ⟨ψ, hψ⟩ ε
  refine ⟨m, hm, fun η hη => ?_⟩
  classical
  let X' : ℝ → Distribution 2 → C(ℂ, ℝ) := fun ε => if h : 0 < ε then X ⟨ε, h⟩ else 0
  let m' : ℝ → ℝ≥0∞ := fun ε => if h : 0 < ε then ENNReal.ofReal (m ⟨ε, h⟩ : ℝ) else 0
  have h1 := hq (normLGFLaw 2) Exq.pin Exq.isNormalized_pin X' m' (fun ε hε => by
    simp only [X', m', dite_eq_left hε]
    exact ⟨hX ⟨ε, hε⟩, hm ⟨ε, hε⟩ (normLGFLaw 2) Exq.pin Exq.isNormalized_pin (X ⟨ε, hε⟩) (hX ⟨ε, hε⟩)⟩) η hη
  obtain ⟨δ₀, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨δ₀, hδ, fun ε hε => ?_⟩
  have h3 := (h2 ⟨ε.2, hε⟩).2
  simp only [m', dite_eq_left (show 0 < (ε : ℝ) from ε.2)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (show 0 < (ε : ℝ) from ε.2).le _)).1 h3

/-- **the cost at an exact point**, `h ∗ ϱ_ε`, with a small loss in the exponent -/
theorem point_bound {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (ϱ : Mollifier 2) {w : Space 2} (hw : w ∈ obox (0 : Space 2) 1) (hw0 : w ≠ 0) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ ε : Scale in Assembly.smallScales, normLGFLaw 2 {h | ENNReal.ofReal (ε.1 ^ (1 - ψ * q - η)) < weightedDistanceIn ψ (mollify ϱ ε h) (obox 0 1) 0 w} ≤ ENNReal.ofReal ζ := by
  have hψ0 : 0 < ψ := hψ
  have hζ4 : 0 < ζ / 4 := by positivity
  obtain ⟨C₁, hC₁, H₁⟩ := Exq.sup_tail ϱ
  obtain ⟨A₂, hA₂, hA₂'⟩ := Exq.exists_bound (P := normLGFLaw 2) Exq.measurable_circ hζ4
  choose X hXe hXs using fun ε : Ioi (0 : ℝ) => exists_heatVersion Exq.isNormalized_pin ε.1 ε.2
  obtain ⟨m, hm, hmb⟩ := exists_normalizer hψ hq hXs
  obtain ⟨δ₀, hδ₀, hmb⟩ := hmb (η / 2) (by positivity)
  let U : Opens ℂ := ⟨Exq.iso.symm '' obox 0 1, Exq.iso.symm.toHomeomorph.isOpenMap _ (HigherDimLFPP.DGZ.isOpen_obox _ _)⟩
  have hU : IsConnected (U : Set ℂ) := ((HigherDimLFPP.DGZ.convex_obox (0 : Space 2) 1).isConnected ⟨w, hw⟩).image _ Exq.iso.symm.continuous.continuousOn
  have h00 : (0 : Space 2) ∈ obox (0 : Space 2) 1 := fun i => by simp
  have htight := (B2.Final.dg20Interfaces_proved.1 ⟨ψ, hψ⟩ q hq m hm).1 (normLGFLaw 2) Exq.pin Exq.isNormalized_pin X hXs U hU (Exq.iso.symm 0) (Exq.iso.symm w) ⟨0, h00, rfl⟩ ⟨w, hw, rfl⟩
    fun e => hw0 (Exq.iso.symm.injective e).symm
  obtain ⟨M, hM, htight⟩ := htight.2 (ζ / 4) hζ4
  have hh := Exq.isWholePlaneGFF_toC Exq.isNormalizedLGF_id.1
  obtain ⟨K, hK, hKb⟩ := Exq.rpow_bound two_pos (1 - ψ * q - η / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((H₁ (ζ / 4) hζ4).and ((Exq.absorb (ψ := ψ) (C := C₁ + A₂) (mul_pos hK hM) (show 0 < η / 2 by positivity)).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).eventually (gt_mem_nhds (lt_min hδ₀ one_pos))))))
  filter_upwards [Exp.eventually_scale_lt (show 0 < (2 : ℝ)⁻¹ ^ N by positivity)] with ε hε
  have hε0 := ε.2
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one hε0 (hε.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (y := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hnN : N ≤ n := by
    by_contra hlt'
    exact absurd (n1.trans hε) (not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  obtain ⟨g1, g2, g3⟩ := hN n hnN
  have n1' : (2 : ℝ)⁻¹ ^ n / 2 ≤ ε.1 := by rw [pow_succ] at n1; linarith
  have hδ : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  let δ : Ioi (0 : ℝ) := ⟨(2 : ℝ)⁻¹ ^ n, hδ⟩
  let B₁ : Set (Distribution 2) := {h | ∃ x ∈ HigherDimLFPP.Osc.box (0 : Space 2) 1, C₁ * √n < |mollify ϱ ε h x - heatMollify ((2 : ℝ)⁻¹ ^ n) (Exq.toC h) (Exq.iso.symm x)|}
  let B₃ : Set (Distribution 2) := {h | A₂ < |LQGMetric.circleAvg (Exq.toC h) 1 0|}
  let B₄ : Set (Distribution 2) := {h | ENNReal.ofReal M < ENNReal.ofReal ((m δ : ℝ)⁻¹) * crossLenIn ψ (X δ h) U {Exq.iso.symm 0} {Exq.iso.symm w}}
  let N' : Set (Distribution 2) := {h | ¬ ∀ z : ℂ, X δ h z = heatMollify ((2 : ℝ)⁻¹ ^ n) (Exq.toC h) z - LQGMetric.circleAvg (Exq.toC h) 1 0}
  have hN' : normLGFLaw 2 N' = 0 := by
    change ∀ᵐ h ∂normLGFLaw 2, ∀ z : ℂ, X δ h z = heatMollify ((2 : ℝ)⁻¹ ^ n) (Exq.toC h) z - LQGMetric.circleAvg (Exq.toC h) 1 0
    filter_upwards [hXe δ, hh.ae_tendstoLocallyUniformly_heatMollify _ hδ.ne'] with h g1 g2 z
    have g3 := LQGMetric.DFGPS.heatMollify_addConst_of_tendsto hδ.ne' ((tendstoLocallyUniformlyOn_univ.2 g2.1).tendsto_at (mem_univ z)) (-LQGMetric.circleAvg (Exq.toC h) 1 0)
    rw [g1 z, sub_eq_add_neg]
    exact g3
  have hB₄ : normLGFLaw 2 B₄ ≤ ENNReal.ofReal (ζ / 4) := (htight ⟨(2 : ℝ)⁻¹ ^ n, hδ, g3.trans_le (min_le_right _ _)⟩).1
  refine (measure_mono (t := (B₁ ∪ B₃) ∪ (B₄ ∪ N')) fun h hh => ?_).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (g1 ε n1' n2) hA₂')) ((measure_union_le _ _).trans (add_le_add hB₄ hN'.le))).trans ?_))
  swap
  · rw [add_zero, ← ENNReal.ofReal_add hζ4.le hζ4.le, ← ENNReal.ofReal_add (by positivity) hζ4.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  by_contra hno
  simp only [mem_union, not_or] at hno
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hno
  refine (not_lt.2 ?_) (show ENNReal.ofReal (ε.1 ^ (1 - ψ * q - η)) < weightedDistanceIn ψ (mollify ϱ ε h) (obox 0 1) 0 w from hh)
  have k4 := not_not.1 k4
  have hmδ : (0 : ℝ) < m δ := (m δ).2
  have a1 : ∀ x ∈ obox (0 : Space 2) 1, |mollify ϱ ε h x - X δ h (Exq.iso.symm x)| ≤ (C₁ + A₂) * √n + (C₁ + A₂) := fun x hx => by
    have b1 : |mollify ϱ ε h x - heatMollify ((2 : ℝ)⁻¹ ^ n) (Exq.toC h) (Exq.iso.symm x)| ≤ C₁ * √n := not_lt.1 fun hl => k1 ⟨x, fun i => (hx i).le, hl⟩
    have b2 : |LQGMetric.circleAvg (Exq.toC h) 1 0| ≤ A₂ := not_lt.1 k2
    rw [k4]
    have b3 : 0 ≤ A₂ * √n := by positivity
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have a2 : crossLenIn ψ (X δ h) U {Exq.iso.symm 0} {Exq.iso.symm w} ≤ ENNReal.ofReal ((m δ : ℝ) * M) := by
    have b1 := mul_le_mul_right (not_lt.1 k3) (ENNReal.ofReal (m δ : ℝ))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hmδ.le, mul_inv_cancel₀ hmδ.ne', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hmδ.le] at b1
  refine (wdi_le_crossLenIn hψ0.le a1 0 w).trans ((mul_le_mul_right a2 _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have c1 : (m δ : ℝ) ≤ ((2 : ℝ)⁻¹ ^ n) ^ (1 - ψ * q - η / 2) := hmb δ (g3.trans_le (min_le_left _ _))
  -- `2^{-n} = ε u`, `1 ≤ u ≤ 2`
  set u := (2 : ℝ)⁻¹ ^ n / ε.1 with hu
  have hu1 : 2 / 2 ≤ u := by rw [hu, le_div_iff₀ hε0]; linarith
  have hu2 : u ≤ 2 := by rw [hu, div_le_iff₀ hε0]; linarith
  have e1 : (2 : ℝ)⁻¹ ^ n = ε.1 * u := by rw [hu]; field_simp
  have c2 : (m δ : ℝ) ≤ ε.1 ^ (1 - ψ * q - η / 2) * K := by
    refine c1.trans ?_
    rw [e1, Real.mul_rpow hε0.le (by linarith)]
    exact mul_le_mul_of_nonneg_left (hKb u hu1 hu2) (Real.rpow_nonneg hε0.le _)
  have c3 : (2 : ℝ) ^ (η / 2 * n) ≤ ε.1 ^ (-(η / 2)) := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le, Real.rpow_natCast]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [le_inv_comm₀ (by positivity) hε0, ← inv_pow]; exact n2
  have hp : 0 < ε.1 ^ (1 - ψ * q - η / 2) := Real.rpow_pos_of_pos hε0 _
  calc Real.exp (ψ * ((C₁ + A₂) * √n + (C₁ + A₂))) * ((m δ : ℝ) * M) ≤ Real.exp (ψ * ((C₁ + A₂) * √n + (C₁ + A₂))) * (ε.1 ^ (1 - ψ * q - η / 2) * K * M) := by gcongr
    _ = ε.1 ^ (1 - ψ * q - η / 2) * (K * M * Real.exp (ψ * ((C₁ + A₂) * √n + (C₁ + A₂)))) := by ring
    _ ≤ ε.1 ^ (1 - ψ * q - η / 2) * ε.1 ^ (-(η / 2)) := mul_le_mul_of_nonneg_left (g2.trans c3) hp.le
    _ = ε.1 ^ (1 - ψ * q - η) := by rw [← Real.rpow_add hε0]; congr 1; ring

end AlmostSureLFPP.Pdi
