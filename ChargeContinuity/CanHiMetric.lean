import AllChargeCovariance.CerFinal
import NonposCharge.Proofs.S13ExiA

/-!
# The metric half of clause (iii) of Definition 1.1, `d ≥ 3`, every sign of the charge

* `ae_finite_points`: almost surely all finite points (`IsFinitePt`) of every connected open set `U` have finite internal distance in `U`.
* `beta_choice`: the choice `β = max(0, √(2d) - 1/(2ξ))`.
* `isFinitePt_of_thick`: a point with `H_i(y)/(i log 2) → -β` is a finite point if `1/20 < ξ (q + β)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace ChargeContinuity.CanHi
open NonposCharge.Proofs.Exi13 AllChargeCovariance.Cer
open AllChargeCovariance (IsStrongMetric setCharge)
open LQGMetric.MetricGeometry

variable {d : ℕ} {ξ q : ℝ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D : ExtMetric (Space d)}

/-- open ring of the label `(z,j)` -/
def rg (z : Space d) (j : ℕ) : Set (Space d) := affE (twoPow (-(j : ℝ))) z '' interior annA

theorem isOpen_rg (z : Space d) (j : ℕ) : IsOpen (rg z j) := Clo12.isOpen_image_affE _ _ isOpen_interior

theorem rg_finite (hd : 2 ≤ d) {L : ℕ} {z : Space d} {j : ℕ} (h : LabelCertified ξ q κ κ f D D L ⊤ z j) {p p' : Space d}
    (hp : p ∈ rg z j) (hp' : p' ∈ rg z j) (hf : IsFinitePt ξ q f p) (hf' : IsFinitePt ξ q f p') : NonposCharge.intDist D (rg z j) p p' < ∞ := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨v', hv', rfl⟩ := hp'
  have h1 := intDist_finite_points h isOpen_interior (Cnt.isConnected_interior_annA hd) interior_subset hv hv' (label_of_isFinitePt hf) (label_of_isFinitePt hf')
  rw [labelMet, affMet_intDist] at h1
  refine lt_top_iff_ne_top.2 fun h2 => h1.ne ?_
  unfold rg at h2
  rw [h2]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (Subtype.prop _)).ne'

theorem rg_dense (hd : 0 < d) (hξ : 0 < ξ) (hD : IsLocallyRegular D) {L : ℕ} {z : Space d} {j : ℕ} (h : LabelCertified ξ q κ κ f D D L ⊤ z j)
    {V : Set (Space d)} (hV : IsOpen V) (hne : (V ∩ rg z j).Nonempty) : ∃ p ∈ V ∩ rg z j, IsFinitePt ξ q f p := by
  obtain ⟨_, hpV, v, hv, rfl⟩ := hne
  obtain ⟨w, hw, hf⟩ := exists_finite_point hd hξ (affMet_isLocallyRegular hD _ _ z) h
    ((hV.preimage (Clo12.continuous_affE (twoPow (-(j : ℝ))) z)).inter isOpen_interior) ⟨v, hpV, hv⟩ (inter_subset_right.trans interior_subset)
  exact ⟨_, ⟨hw.1, mem_image_of_mem _ hw.2⟩, isFinitePt_of_label hf⟩

/-- Rings with centre in a dense set are a neighbourhood basis. -/
theorem exists_rg (hd : 0 < d) {Z : Set (Space d)} (hZ : Dense Z) {U : Set (Space d)} (hU : IsOpen U) {x : Space d} (hx : x ∈ U) :
    ∃ z ∈ Z, ∃ j : ℕ, x ∈ rg z j ∧ rg z j ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨σ, hσ, h2⟩ := exists_obox_sub (d := d) hδ
  have hpow : Tendsto (fun J : ℕ => 32 * (2 : ℝ) ^ (-(J : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 32
    rw [mul_zero] at h1
    refine h1.congr fun J => ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨j, hj⟩ := (hpow.eventually (gt_mem_nhds hσ)).exists
  set r := (2 : ℝ) ^ (-(j : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let i₀ : Fin d := ⟨0, hd⟩
  -- the target region for the centre
  let c : Space d := x + EuclideanSpace.single i₀ r
  obtain ⟨z, hzc, hzZ⟩ := hZ.inter_open_nonempty (obox c (r / 2)) (HigherDimLFPP.DGZ.isOpen_obox _ _) ⟨c, fun i => by simp; positivity⟩
  have hci : ∀ i, |c i - x i| ≤ r := fun i => by
    by_cases hi : i = i₀
    · subst hi; simp [c, abs_of_pos hr0]
    · simp [c, hi, hr0.le]
  have hc0 : c i₀ - x i₀ = r := by simp [c]
  refine ⟨z, hzZ, j, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (affE (twoPow (-(j : ℝ))) z).surjective x
    refine ⟨v, interior_maximal (s := (annA : Set (Space d))) (t := obox 0 16 \ cbox 0 (1 / 16)) (fun w hw => ⟨fun i => (hw.1 i).le, fun h => hw.2 fun i => (h i).le⟩)
      ((HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _)) ⟨?_, fun h => ?_⟩, hv⟩
    · refine (affE_mem_obox (r := twoPow (-(j : ℝ))) (z := z)).1 ?_
      rw [hv]
      intro i
      have h3 := hzc i
      have h4 := hci i
      change |x i - z i| < 16 * r
      have h5 := abs_sub_le (x i) (c i) (z i)
      rw [abs_sub_comm (x i) (c i), abs_sub_comm (c i) (z i)] at h5
      linarith
    · have h6 := (affE_mem_cbox (r := twoPow (-(j : ℝ))) (z := z)).2 h i₀
      rw [hv] at h6
      change |x i₀ - z i₀| ≤ 1 / 16 * r at h6
      have h3 := abs_lt.1 (hzc i₀)
      have h7 := abs_le.1 h6
      linarith [h3.1, h3.2, h7.1, h7.2]
  · rintro _ ⟨v, hv, rfl⟩
    refine hball (h2 _ _ fun i => ?_)
    have h3 := (affE_mem_cbox (r := twoPow (-(j : ℝ))) (z := z)).2 (interior_subset hv).1 i
    change |_ - z i| ≤ 16 * r at h3
    have h4 := hzc i
    have h5 := hci i
    have h6 := abs_sub_le (affE (twoPow (-(j : ℝ))) z v i) (z i) (x i)
    have h7 := abs_sub_le (z i) (c i) (x i)
    linarith

/-- If every label with centre in a dense set is certified for SOME constant, all finite points of a connected open set have finite internal distance. -/
theorem finite_points_internal (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsLocallyRegular D) {Z : Set (Space d)} (hZ : Dense Z)
    (h : ∀ z ∈ Z, ∀ j : ℕ, ∃ L : ℕ, LabelCertified ξ q κ κ f D D L ⊤ z j) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hfx : IsFinitePt ξ q f x) (hfy : IsFinitePt ξ q f y) : NonposCharge.intDist D U x y < ∞ := by
  have hd0 : 0 < d := by omega
  let A : Set (Space d) := {u | ∃ V, IsOpen V ∧ u ∈ V ∧ ∀ p ∈ V ∩ U, IsFinitePt ξ q f p → NonposCharge.intDist D U x p < ∞}
  have key : ∀ u ∈ U, ∃ V, IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧ ∀ p ∈ V, ∀ p' ∈ V, IsFinitePt ξ q f p → IsFinitePt ξ q f p' → NonposCharge.intDist D U p p' < ∞ := fun u hu => by
    obtain ⟨z, hz, j, h1, h2⟩ := exists_rg hd0 hZ hU hu
    obtain ⟨L, hL⟩ := h z hz j
    exact ⟨_, isOpen_rg z j, h1, h2, fun p hp p' hp' hf hf' => (internalEDist_anti (image_mono h2) _ _).trans_lt (rg_finite hd hL hp hp' hf hf')⟩
  have dense : ∀ V, IsOpen V → (V ∩ U).Nonempty → ∃ p ∈ V ∩ U, IsFinitePt ξ q f p := fun V hV ⟨u, huV, hu⟩ => by
    obtain ⟨z, hz, j, h1, h2⟩ := exists_rg hd0 hZ hU hu
    obtain ⟨L, hL⟩ := h z hz j
    obtain ⟨p, hp, hf⟩ := rg_dense hd0 hξ hD hL hV ⟨u, huV, h1⟩
    exact ⟨p, ⟨hp.1, h2 hp.2⟩, hf⟩
  have hAo : IsOpen A := isOpen_iff_forall_mem_open.2 fun u ⟨V, hV, hu, hp⟩ => ⟨V, fun w hw => ⟨V, hV, hw, hp⟩, hV, hu⟩
  have hsub : U ⊆ A := by
    by_contra hcon
    obtain ⟨w, hwU, hwA⟩ := not_subset.1 hcon
    let B : Set (Space d) := {u | u ∈ U ∧ u ∉ A}
    have hBo : IsOpen B := isOpen_iff_forall_mem_open.2 fun u ⟨hu, huA⟩ => by
      obtain ⟨V, hV, huV, hVU, hp⟩ := key u hu
      refine ⟨V, fun v hv => ⟨hVU hv, fun ⟨V', hV', hvV', hp'⟩ => huA ?_⟩, hV, huV⟩
      obtain ⟨p, ⟨⟨hpV, hpV'⟩, hpU⟩, hf⟩ := dense (V ∩ V') (hV.inter hV') ⟨v, ⟨hv, hvV'⟩, hVU hv⟩
      exact ⟨V, hV, huV, fun p' hp1 hf' => (iD_tri D U x p p').trans_lt (ENNReal.add_lt_top.2 ⟨hp' p ⟨hpV', hpU⟩ hf, hp p hpV p' hp1.1 hf hf'⟩)⟩
    obtain ⟨V, hV, hxV, -, hp⟩ := key x hx
    obtain ⟨u, -, h1, h2⟩ := hUc A B hAo hBo (fun u hu => or_iff_not_imp_left.2 fun h => ⟨hu, h⟩)
      ⟨x, hx, V, hV, hxV, fun p hp1 hf => hp x hxV p hp1.1 hfx hf⟩ ⟨w, hwU, hwU, hwA⟩
    exact h2.2 h1
  obtain ⟨V, -, hyV, hp⟩ := hsub hy
  exact hp y ⟨hyV, hy⟩ hfy

/-- **Clause (iii), metric half, every sign of the charge, `d ≥ 3`.** A.s. all finite points of all connected open sets have finite internal distance. -/
theorem ae_finite_points [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongMetric ξ (setCharge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → IsPreconnected U → ∀ x ∈ U, ∀ y ∈ U,
      IsFinitePt ξ (charge K ξ) (S.levels ω) x → IsFinitePt ξ (charge K ξ) (S.levels ω) y → NonposCharge.intDist (S.barMet X ω) U x y < ∞ := by
  have := S.isProbabilityMeasure
  obtain ⟨Z, hZc, hZ⟩ := TopologicalSpace.exists_countable_dense (Space d)
  have h1 : ∀ z ∈ Z, ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ L : ℕ, LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) L ⊤ z j := fun z _ => by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨L, hL⟩ := cert_label hd hξ hX.strong (unitCertificate hd K hξ hX) (p₀ := (ε : ℝ)) (by exact_mod_cast hε)
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine le_trans (measure_mono ?_) (hL S z j)
    intro ω hω h
    exact hω ⟨L, h⟩
  filter_upwards [(ae_ball_iff hZc).2 h1, ae_isLocallyRegular_barMet hd hξ hX.strong S] with ω h2 h3 U hU hUc x hx y hy hfx hfy
  exact finite_points_internal (by omega) hξ h3 hZ h2 hU hUc hx hy hfx hfy

end ChargeContinuity.CanHi

namespace ChargeContinuity.CanHi
open NonposCharge.Proofs

/-- One choice of the parameter for every sign of the charge: `β = max 0 (√(2d) - 1/(2ξ))`. -/
theorem beta_choice {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    0 ≤ max 0 (√(2 * d) - 1 / (2 * ξ)) ∧ max 0 (√(2 * d) - 1 / (2 * ξ)) < √(2 * d) ∧ 1 / 2 ≤ ξ * (charge K ξ + max 0 (√(2 * d) - 1 / (2 * ξ))) := by
  have hs : 0 < √(2 * (d : ℝ)) := Real.sqrt_pos.2 (by have : 0 < d := by omega
                                                      positivity)
  have h := chi_le_mul_sqrt hd K hξ
  have h1 : ξ * charge K ξ = 1 - chi K ξ := by simp only [chi]; ring
  have h2 : ξ * (√(2 * d) - 1 / (2 * ξ)) = ξ * √(2 * d) - 1 / 2 := by field_simp
  have h3 : ξ * (√(2 * d) - 1 / (2 * ξ)) ≤ ξ * max 0 (√(2 * d) - 1 / (2 * ξ)) := mul_le_mul_of_nonneg_left (le_max_right _ _) hξ.le
  exact ⟨le_max_left _ _, max_lt hs (sub_lt_self _ (by positivity)), by rw [mul_add]; linarith⟩

/-- The thick point criterion: `η_i(y)/(i log 2) → -β` and `1/20 < ξ(q+β)` give a finite point. -/
theorem isFinitePt_of_thick {d : ℕ} {ξ q β : ℝ} (hξ : 0 < ξ) {η : ℕ → Space d → ℝ} {y : Space d}
    (h : Tendsto (fun i : ℕ => η i y / (i * Real.log 2)) atTop (𝓝 (-β))) (hβ : 1 / 20 < ξ * (q + β)) : IsFinitePt ξ q η y := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ := (ξ * (q + β) - 1 / 20) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1 := (h.eventually (gt_mem_nhds (show -β < -β + δ / ξ by have := div_pos hδ0 hξ; linarith))).and (eventually_gt_atTop 0)
  have hsum : Summable fun i : ℕ => (2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * η i y) := by
    have hg : Summable fun i : ℕ => ((2 : ℝ) ^ (-δ)) ^ i :=
      summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    refine Summable.of_norm_bounded_eventually_nat hg ?_
    filter_upwards [h1] with i hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi.2
    have h2 := (div_lt_iff₀ (mul_pos hi0 hl)).1 hi.1
    have h3 : ξ * η i y ≤ (-(ξ * β) + δ) * (i * Real.log 2) := by
      have := mul_le_mul_of_nonneg_left h2.le hξ.le
      refine this.trans (le_of_eq ?_); field_simp
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : ξ * (q + β) = 2 * δ + 1 / 20 := by rw [hδ]; ring
    have h5 : 0 < i * Real.log 2 := mul_pos hi0 hl
    have h6 : (-(ξ * q) + 1 / 20) + (-(ξ * β) + δ) = -δ := by linarith [mul_add ξ q β]
    calc _ ≤ Real.log 2 * ((-(ξ * q) + 1 / 20) * i) + (-(ξ * β) + δ) * (i * Real.log 2) := by linarith
      _ = ((-(ξ * q) + 1 / 20) + (-(ξ * β) + δ)) * (i * Real.log 2) := by ring
      _ = _ := by rw [h6]; ring
  unfold IsFinitePt gFun
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) (lt_top_iff_ne_top.2 hsum.tsum_ofReal_ne_top)
  split_ifs
  · exact le_rfl
  · exact zero_le

end ChargeContinuity.CanHi
