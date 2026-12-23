import NonposCharge.Proofs.S11CntAD
import NonposCharge.Proofs.S11CntAE
import NonposCharge.Proofs.S11CntH
import NonposCharge.Proofs.S11CntI
import NonposCharge.Proofs.S11CntJ
import NonposCharge.Proofs.S11CntK
import NonposCharge.Proofs.S11Ext
import NonposCharge.Proofs.S11Win
import NonposCharge.Proofs.S11Res
import NonposCharge.Proofs.S11ProfErgodic

/-!
# Proposition 11.17 (`prop:count`): near-extremal pairs of cubes are rare
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

namespace Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

/-- The set `𝔒₁`. -/
theorem exists_O1 (hS : IsScaleSystem K ξ A Pi) {ϑ₁ : ℝ} {Bd G : Set O} (hBd : MeasurableSet Bd) (hPi : Pi Bd ≤ ENNReal.ofReal (ϑ₁ / 20)) (hG : G ∈ ae Pi) :
    ∃ O₁ : Set O, MeasurableSet O₁ ∧ Pi O₁ᶜ ≤ ENNReal.ofReal ϑ₁ ∧ O₁ ⊆ G ∧ ∀ ω ∈ O₁, ∀ m : ℕ, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ A.shift^[j] ω ∈ Bd} : ℝ) ≤ 1 / 20 * (2 * m + 1) := by
  have := hS.probability
  obtain ⟨E, hE⟩ : ∃ E, E = {ω | ∃ n : ℕ, 1 / 20 * (n : ℝ) < ({i | i < n ∧ A.shift^[i] ω ∈ Bd} : Set ℕ).ncard} := ⟨_, rfl⟩
  have h1 : Pi E ≤ ENNReal.ofReal ϑ₁ := by
    have h2 := (two_ergodic_facts Pi hS.invariant hBd).1 (1 / 20) (by norm_num)
    rw [← hE] at h2
    refine h2.trans ((mul_le_mul' le_rfl hPi).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h0 : Pi Gᶜ = 0 := hG
  refine ⟨(toMeasurable Pi (Gᶜ ∪ E))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_, fun ω hω m => ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    refine (measure_union_le _ _).trans ?_
    rw [h0, zero_add]; exact h1
  · by_contra h
    exact hω (subset_toMeasurable _ _ (Or.inl h))
  · have h2 : ω ∉ E := fun h => hω (subset_toMeasurable _ _ (Or.inr h))
    rw [hE] at h2
    have h3 : (({i | i < 2 * m + 1 ∧ A.shift^[i] ω ∈ Bd} : Set ℕ).ncard : ℝ) ≤ 1 / 20 * ((2 * m + 1 : ℕ) : ℝ) := not_lt.1 fun h => h2 ⟨_, h⟩
    refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (t := {i | i < 2 * m + 1 ∧ A.shift^[i] ω ∈ Bd}) (fun j hj => ⟨Nat.lt_succ_iff.2 hj.2.1, hj.2.2⟩) ((Set.finite_Iio (2 * m + 1)).subset fun j hj => hj.1))) (h3.trans (le_of_eq (by push_cast; ring)))

omit [MeasurableSpace O] in
theorem regW_ae (hA : IsScaleFamily K ξ A) {ω : O} (V : A.Field K ω) (h : ∀ᵐ p ∂A.law ω, LeMul 1 p) (b' : ℕ) : ∀ᵐ p ∂V.windowLaw b', RegW V ξ p := by
  filter_upwards [Win.ae_window hA V b' (hA.regular ω), Win.ae_window hA V b' h] with p hr hl
  have hw : Continuous fun x => Real.exp (ξ * p.1 x) := Real.continuous_exp.comp (continuous_const.mul p.1.continuous)
  refine ⟨weylMet_isLocallyRegular hr.1 hw fun _ => Real.exp_pos _, weylMet_isLocallyRegular hr.2 hw fun _ => Real.exp_pos _, fun q => ?_⟩
  refine Nor.weylMet_mono hr.1 hr.2 (fun x y => ?_) hw (fun _ => Real.exp_pos _) q.1 q.2
  have := hl x y
  rwa [ENNReal.ofReal_one, one_mul] at this

end Cnt

open Cnt Ext Sys in
/-- **Proposition 11.17** (`prop:count`), near-extremal pairs of cubes are rare, under the assumption (11.1), with `γ = C_7 √B`. The probability bound is for every pair of compact sets. -/
theorem near_extremal_pairs_rare (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    (hne : IsUnequal A Pi) {C₇ : ℝ} (hC₇ : IsWindowExponent K ξ A Pi C₇) {B AQ ϑ₁ : ℝ} (hB : 1 ≤ B) (hAQ : 1 ≤ AQ) (hϑ : ϑ₁ ∈ Ioo (0 : ℝ) 1) :
    ∃ (m₀ : ℕ) (O₁ : Set O), MeasurableSet O₁ ∧ Pi O₁ᶜ ≤ ENNReal.ofReal ϑ₁ ∧ ∀ ω ∈ O₁, ∀ (V : A.Field K ω) (b m : ℕ), m₀ ≤ m →
      ∀ B₁ B₂ : Set (Space d), IsCompact B₁ → IsCompact B₂ → B₁ ⊆ cbox 0 4.6 \ obox 0 4.4 → B₂ ⊆ cbox 0 7.6 \ obox 0 7.4 →
        V.windowLaw b {p | intSetDist (V.winD ξ p) ringU B₁ B₂ ≤ ENNReal.ofReal AQ ∧
          intSetDist (V.winD ξ p) ringU B₁ B₂ ≤
            intSetDist (V.winE ξ p) ringU B₁ B₂ + ENNReal.ofReal ((2 : ℝ) ^ (-(6 * (C₇ * √B) * m)))} ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(B * m))) := by
  have hA := hS.toIsScaleFamily
  have hd2 : 2 ≤ d := by omega
  have hγ : 1 ≤ C₇ * √B := one_le_mul_of_one_le_of_one_le hC₇.1 (Real.one_le_sqrt.2 hB)
  obtain ⟨LE, Ac, θ, b₂, mE, -, hAc, hθ, hb₂, hext⟩ := near_extremal_paths hd hξ hq hS hN hC₇ hB hAQ
  obtain ⟨Rk, hRk⟩ := exists_isKernelRadius K
  obtain ⟨b₀, hb₀⟩ := exists_isBaseShift K hRk
  obtain ⟨v, hv⟩ := Cnt.exists_profileList (K := K) hd hξ b₀
  have hvb : ∀ i, NonposCharge.IsBump ((v i).T K) := fun i => by
    obtain ⟨_, _, _, _, _, _, -, h⟩ := hv.2 i
    exact h.bump
  have hvs : ∀ i, tsupport (v i).toFun ⊆ profR b₀ := fun i => by
    obtain ⟨_, _, _, _, _, _, -, h⟩ := hv.2 i
    exact h.support
  have hv1 : ∀ i, ∀ p : ℝ × Space d, 1 ≤ p.1 → (v i).toFun p = 0 := fun i p hp => image_eq_zero_of_notMem_tsupport fun h => by
    have h1 : p.1 < (2 : ℝ) ^ (-(b₀ : ℝ)) := (hvs i h).1.2
    have h2 : (2 : ℝ) ^ (-(b₀ : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
    linarith
  obtain ⟨b, p₀, hb12, hp₀, hden⟩ := exists_density hd K hb₀ (ϑ := 1 / 10) (B := B + 3 + 2 * d) ⟨by norm_num, by norm_num⟩ (by positivity)
  obtain ⟨a₀, ha₀, hc⟩ := coarse_small hd K (half_pos hp₀)
  obtain ⟨L₁, hL₁⟩ := cert_zero hd hξ hA (p₀ := p₀ / 2 / 2) (by positivity)
  obtain ⟨L₀, hL₀⟩ := Cnt.exists_stableLevel (d := d) hd hξ (charge K ξ) (max L₁ 1) (a := a₀ + 1) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = max L₀ LE := ⟨_, rfl⟩
  have hLs := hL₀ L (hL ▸ le_max_left _ _)
  have hLE : LE ≤ L := hL ▸ le_max_right _ _
  obtain ⟨ℓ₀, hell⟩ := Cnt.exists_crossConst (d := d) hd hξ (charge K ξ) L
  have hℓ₀ := hell.1
  obtain ⟨As, b₁, hAs, hb₁, hres⟩ := restoration hd hξ (charge K ξ) L
  have hε₀ : ℓ₀ / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hℓ₀.1], by linarith [hℓ₀.2]⟩
  obtain ⟨M, Bd, hM, hBdm, hBdP, hBd⟩ := env_bad hd hξ hq hS hN hne hb₀ hv (L₁ := max L₁ 1) (a := a₀ + 1) (AP := Ac) (le_max_right _ _) (by linarith) hAc hLs hell hε₀ (half_pos hp₀)
    (fun ω hω V => by
      refine le_trans (measure_mono ?_) (hL₁ ω hω V)
      intro p hp h
      exact hp (Certified.mono h (le_max_left _ _))) (η := ϑ₁ / 20) (by linarith [hϑ.1])
  obtain ⟨K₁, hK₁, hnoise⟩ := exists_noise_bound v M hp₀
  choose 𝒵 hZ1 hZ2 hZ3 using exists_colors d
  obtain ⟨m₁, h1⟩ := count_prob (B := B) hd2 hξ hA hv1 hvb hγ hθ hb₂ hAc hℓ₀ rfl hAs hb₁.1 hAQ hK₁ hM hZ1 hZ2
  obtain ⟨m₂, h2⟩ := Win.part_e hd hξ hq hA hB (κ₀ := 1 / 2 * (ℓ₀ / (8 * As)) * θ) (by have := hℓ₀.1; have := hθ.1; positivity)
  obtain ⟨m₃, h3⟩ := exists_poly hθ.1 b₂⁻¹ 0
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (2 : ℝ) ^ (12 * d) * (12 : ℕ) ^ d * ((b + b₀ : ℕ) * 3) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨m₄, h4⟩ := exists_poly one_pos (2 * (2 + 2 * Y)) 0
  obtain ⟨O₁, hO1, hO2, hO3, hO4⟩ := exists_O1 hS hBdm hBdP (inter_mem (Win.goodO_mem hS hN) (inter_mem hext (hN.mono fun ω h => h.2.1)))
  refine ⟨max 6 (max mE (max m₁ (max m₂ (max m₃ (max m₄ (b + b₀)))))), O₁, hO1, hO2, fun ω hω V b' m hm B₁ B₂ hc1 hc2 hB₁ hB₂ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hO3 hω
  simp only [max_le_iff] at hm
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hm
  have hreg := regW_ae hA V g3 b'
  have hsm : b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) ≤ 1 := by
    have := h3 m e4
    rw [pow_zero, mul_one] at this
    rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos two_pos _)]; exact this
  have hX := num_centers (B := B) (X := ((b + b₀ : ℕ) : ℝ)) d m (Nat.cast_nonneg _)
  rw [← hY] at hX
  have hcon := contract_windows (AP := Ac) (ℓ₀ := ℓ₀) hd hξ hA hvb hε₀.1 hM (by omega : 1 ≤ b) (hden A hA) ha₀ hp₀ (fun ω V => hc V b) hBd g1 V b' m e6
  have hnoi := noise_windows hd hA hvs (hden A hA) V (hnoise V) b' m e6
  have hgood := good_prob (AQ := AQ) (γ := C₇ * √B) (θ := θ) (b₂ := b₂) (LE := LE) (κ₀ := 1 / 2 * (ℓ₀ / (8 * As)) * θ) hY0 hreg (g2 V b' m e1) (hcon.trans (ENNReal.ofReal_le_ofReal hX)) (hnoi.trans (ENNReal.ofReal_le_ofReal hX))
    (h2 ω g1 V b' m e3) (by have := h4 m e5; rwa [pow_zero, mul_one, one_mul] at this)
  have hcount := h1 m e2 ω V b' hreg hc1 hc2 hB₁ hB₂
  refine (measure_mono (fun p hp => ?_)).trans ((measure_union_le _ _).trans ((add_le_add hgood hcount).trans ?_))
  · by_cases hg : GoodEv V ξ v Bd (C₇ * √B) AQ Ac θ b₂ ℓ₀ (ℓ₀ / 16) K₁ (1 / 2 * (ℓ₀ / (8 * As)) * θ) LE M m p
    · exact Or.inr (event_sub hd2 hξ V hvb hg hLE hres (by linarith) hAc hb₂ hAQ e0 hsm (hO4 ω hω m) hZ3 hc1 hc2 hB₁ hB₂ hp.1 hp.2)
    · exact Or.inl hg
  · have p1 : (0 : ℝ) < (2 : ℝ) ^ (-(B * m)) := Real.rpow_pos_of_pos two_pos _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end NonposCharge.Proofs
