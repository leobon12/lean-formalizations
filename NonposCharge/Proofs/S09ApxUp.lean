import NonposCharge.Proofs.S09ApxLow
import NonposCharge.Proofs.S05MtaTO

/-!
# Proposition 9.9 (`prop:certapprox`), part 3: tools for (C3)-(C5)

`supNhd_cubeUnion`: the `2^{-ℓ}`-neighborhood of a union of cubes of side `2^{-ℓ}` is a union of such cubes. `gCost_le`, `cCost_le`: the costs `𝔤_ℓ`, `𝔠_ℓ` of Proposition 5.7 divided by `a_t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

variable {d : ℕ}

/-! ### Neighborhoods of unions of cubes -/

theorem supNhd_cubeUnion {l : ℕ} {T : Set (Space d)} (hT : IsCubeUnion l T) : IsCubeUnion l (supNhd T ((2 : ℝ) ^ (-(l : ℝ)))) := by
  classical
  obtain ⟨F, rfl⟩ := hT
  set s : ℝ := (2 : ℝ) ^ (-(l : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  refine ⟨(F ×ˢ Fintype.piFinset fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)).image fun p => p.1 + p.2, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨y, hy, hxy⟩
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
    let e : Zd d := fun i => if x i < s * v i then -1 else if s * (v i + 1) < x i then 1 else 0
    refine mem_iUnion₂.2 ⟨v + e, Finset.mem_image.2 ⟨(v, e), Finset.mem_product.2 ⟨hv, Fintype.mem_piFinset.2 fun i => ?_⟩, rfl⟩, fun i => ?_⟩
    · simp only [e]; split_ifs <;> simp
    · have h1 := abs_le.1 (hxy i)
      have h2 := hyv i
      rw [← hs] at h2 ⊢
      have he : (((v + e) i : ℤ) : ℝ) = v i + (e i : ℤ) := by simp
      rw [he]
      simp only [e]
      split_ifs with h3 h4 <;> push_cast <;> constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    obtain ⟨⟨v, e⟩, hve, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hv, he⟩ := Finset.mem_product.1 hve
    refine ⟨WithLp.toLp 2 fun i => max (s * v i) (min (x i) (s * (v i + 1))), mem_iUnion₂.2 ⟨v, hv, fun i => ?_⟩, fun i => ?_⟩
    · change s * v i ≤ max (s * v i) (min (x i) (s * (v i + 1))) ∧ max (s * v i) (min (x i) (s * (v i + 1))) ≤ s * (v i + 1)
      exact ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩
    · have h1 := hxw i
      rw [← hs] at h1
      have h2 : (e i : ℝ) = -1 ∨ (e i : ℝ) = 0 ∨ (e i : ℝ) = 1 := by
        have h := Fintype.mem_piFinset.1 he i
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h <;> simp [h]
      have he : (((v + e) i : ℤ) : ℝ) = v i + (e i : ℤ) := by simp
      rw [he] at h1
      change |x i - max (s * v i) (min (x i) (s * (v i + 1)))| ≤ s
      have h3 : -1 ≤ (e i : ℝ) ∧ (e i : ℝ) ≤ 1 := by rcases h2 with h | h | h <;> rw [h] <;> norm_num
      have h4 : s * (v i) - s ≤ x i := by nlinarith [h1.1, h3.1]
      have h5 : x i ≤ s * (v i + 1) + s := by nlinarith [h1.2, h3.2]
      rcases le_total (x i) (s * (v i + 1)) with h6 | h6
      · rw [min_eq_left h6]
        rcases le_total (s * (v i : ℝ)) (x i) with h7 | h7
        · rw [max_eq_right h7, sub_self, abs_zero]; exact hs0.le
        · rw [max_eq_left h7, abs_le]; constructor <;> linarith
      · rw [min_eq_right h6, max_eq_right (by nlinarith), abs_le]; constructor <;> linarith

theorem isConnected_supNhd {T : Set (Space d)} (hT : IsConnected T) {r : ℝ} (hr : 0 ≤ r) : IsConnected (supNhd T r) := by
  have h1 : IsConnected (cbox (0 : Space d) r) := (PositiveQMetric.convex_cbox' _ _).isConnected ⟨0, fun i => by simpa using hr⟩
  have h2 := (hT.prod h1).image (fun p : Space d × Space d => p.1 + p.2) (continuous_fst.add continuous_snd).continuousOn
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨(y, x - y), ⟨hy, fun i => by simpa using hx i⟩, add_sub_cancel _ _⟩
  · rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    exact ⟨y, hy, fun i => by simpa using hw i⟩

/-! ### The radii `P₀(ℓ) 2^{-ℓ}` -/

theorem exists_poly_small (P₀ : Polynomial ℝ) : ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → 16 * P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) := by
  obtain ⟨b, hb, hP⟩ := S05Mta.poly_bound P₀
  set n := P₀.natDegree with hn
  have hlog := Real.log_pos one_lt_two
  have h1 : Tendsto (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(Real.log 2 / 2) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
  have h2 : Tendsto (fun l : ℕ => (1 + (l : ℝ))) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).const_mul (16 * b * Real.exp (Real.log 2 / 2))
  rw [mul_zero] at h3
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (h3.eventually (ge_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  have h4 := hl₀ l hl
  simp only [Function.comp_apply, Real.rpow_natCast] at h4
  have e1 : Real.exp (Real.log 2 / 2) * Real.exp (-(Real.log 2 / 2) * (1 + (l : ℝ))) = (2 : ℝ) ^ (-(l : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; ring
  have e2 : (2 : ℝ) ^ (-(l : ℝ)) = (2 : ℝ) ^ (-(l : ℝ) / 2) * (2 : ℝ) ^ (-(l : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have h5 : 0 < (2 : ℝ) ^ (-(l : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have h6 : 16 * P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ 1 := by
    refine le_trans ?_ h4
    calc 16 * P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ 16 * (b * (1 + (l : ℝ)) ^ n) * (2 : ℝ) ^ (-(l : ℝ) / 2) := by
          have := hP l l.cast_nonneg; gcongr
      _ = _ := by rw [← e1]; ring
  rw [e2, ← mul_assoc]
  exact mul_le_of_le_one_left h5.le h6

/-! ### The costs -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem gCost_le (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cb : ℝ} (hCb : 0 < Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : DepthParam d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), (D.B = fun t => Cb * S.a ξ t) →
      ∀ (t : ℝ≥0) (l : ℕ) (x : Space d) (ω : Ω), 0 ≤ S.gCost ξ D t l x ω ∧
        ENNReal.ofReal (S.a ξ t)⁻¹ * ENNReal.ofReal (S.gCost ξ D t l x ω) ≤ ENNReal.ofReal C * gFun ξ (charge K ξ) (S.levels ω) (⌊t⌋₊ : ℕ∞) l x := by
  obtain ⟨C, hC, hr⟩ := ratio_bounds hd K hξ hq (δ := 1 / 40) (by norm_num)
  have hC0 : 0 < C := by linarith
  refine ⟨Cb * C, by positivity, fun D {Ω _ P} S hB t l x ω => ?_⟩
  have ha := S.a_pos hξ t
  have hterm : ∀ i ∈ Finset.Icc l ⌊t⌋₊, 0 ≤ (2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) * D.B (t - i) * Real.exp (ξ * S.H 0 i x ω) := fun i _ => by
    have := S.a_pos hξ (t - i)
    rw [hB]; positivity
  refine ⟨Finset.sum_nonneg hterm, ?_⟩
  rw [Setup.gCost, ENNReal.ofReal_sum_of_nonneg hterm, Finset.mul_sum, gFun, ← ENNReal.tsum_mul_left]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (ENNReal.sum_le_tsum (Finset.Icc l ⌊t⌋₊))
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have hit : (i : ℝ≥0) ≤ t := (Nat.cast_le.2 h2).trans (Nat.floor_le t.2)
  rw [ite_eq_left ⟨h1, by exact_mod_cast h2⟩, ← ENNReal.ofReal_mul (inv_pos.2 ha).le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := (hr S t i hit).2
  have e : (2 : ℝ) ^ ((-(ξ * charge K ξ) + 1 / 20) * (i : ℝ)) = (2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) * (2 : ℝ) ^ ((chi K ξ + 1 / 40) * (i : ℝ)) := by
    rw [← Real.rpow_add two_pos, chi]; congr 1; ring
  have h4 : 0 < (2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) := Real.rpow_pos_of_pos two_pos _
  rw [hB]
  calc (S.a ξ t)⁻¹ * ((2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) * (Cb * S.a ξ (t - i)) * Real.exp (ξ * S.H 0 i x ω))
      ≤ (S.a ξ t)⁻¹ * ((2 : ℝ) ^ (-(1 - 1 / 40) * (i : ℝ)) * (Cb * (C * (2 : ℝ) ^ ((chi K ξ + 1 / 40) * (i : ℝ)) * S.a ξ t)) * Real.exp (ξ * S.H 0 i x ω)) := by gcongr
    _ = Cb * C * ((2 : ℝ) ^ ((-(ξ * charge K ξ) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * S.levels ω i x)) := by
        rw [e]; simp only [Setup.levels]; field_simp

theorem cCost_le (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cb : ℝ} (hCb : 0 < Cb) (C₁ : ℝ) :
    ∃ c₂ : ℝ, ∀ (D : DepthParam d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), (D.B = fun t => Cb * S.a ξ t) →
      ∀ (t : ℝ≥0) (l : ℕ) (ω : Ω), 1 ≤ l → (l : ℝ≥0) ≤ t → (∀ x ∈ D.geo.dom, S.H 0 l x ω ≤ C₁ * l) →
        0 ≤ S.cCost ξ D t l ω ∧ ENNReal.ofReal (S.a ξ t)⁻¹ * ENNReal.ofReal (S.cCost ξ D t l ω) ≤ ENNReal.ofReal ((2 : ℝ) ^ (c₂ * l)) := by
  obtain ⟨C, hC, hr⟩ := ratio_bounds hd K hξ hq (δ := 1 / 40) (by norm_num)
  have hC0 : 0 < C := by linarith
  set E : ℝ := max 1 (Cb * C) with hE
  have hE1 : 1 ≤ E := le_max_left _ _
  have hE0 : 0 < E := by linarith
  refine ⟨((d : ℝ) + 1) + Real.logb 2 E + (chi K ξ + 1 / 40) + ξ * C₁ / Real.log 2, fun D {Ω _ P} S hB t l ω hl hlt hsup => ?_⟩
  have ha := S.a_pos hξ t
  have ha' := S.a_pos hξ (t - l)
  have hlog := Real.log_pos one_lt_two
  have hsup' : supOn (fun x => S.H 0 l x ω) D.geo.dom ≤ C₁ * l := csSup_le (D.geo.isConnected_dom.nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hsup x hx)
  refine ⟨by rw [Setup.cCost, hB]; positivity, ?_⟩
  rw [← ENNReal.ofReal_mul (inv_pos.2 ha).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := (hr S t l hlt).2
  have hexp : Real.exp (ξ * supOn (fun x => S.H 0 l x ω) D.geo.dom) ≤ (2 : ℝ) ^ (ξ * C₁ / Real.log 2 * l) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hsup' hξ.le).trans (le_of_eq ?_))
    field_simp
  have hEl : Cb * C ≤ (2 : ℝ) ^ (Real.logb 2 E * l) := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hE0, Real.rpow_natCast]
    exact (le_max_right _ _).trans (le_self_pow₀ hE1 (by omega))
  have h5 : 0 < (2 : ℝ) ^ (((d : ℝ) + 1) * l) := Real.rpow_pos_of_pos two_pos _
  have h6 : 0 < (2 : ℝ) ^ ((chi K ξ + 1 / 40) * (l : ℝ)) := Real.rpow_pos_of_pos two_pos _
  rw [Setup.cCost, hB]
  calc (S.a ξ t)⁻¹ * ((2 : ℝ) ^ (((d : ℝ) + 1) * l) * (Cb * S.a ξ (t - l)) * Real.exp (ξ * supOn (fun x => S.H 0 l x ω) D.geo.dom))
      ≤ (S.a ξ t)⁻¹ * ((2 : ℝ) ^ (((d : ℝ) + 1) * l) * (Cb * (C * (2 : ℝ) ^ ((chi K ξ + 1 / 40) * (l : ℝ)) * S.a ξ t)) * (2 : ℝ) ^ (ξ * C₁ / Real.log 2 * l)) := by gcongr
    _ = (2 : ℝ) ^ (((d : ℝ) + 1) * l) * (Cb * C) * (2 : ℝ) ^ ((chi K ξ + 1 / 40) * (l : ℝ)) * (2 : ℝ) ^ (ξ * C₁ / Real.log 2 * l) := by field_simp
    _ ≤ (2 : ℝ) ^ (((d : ℝ) + 1) * l) * (2 : ℝ) ^ (Real.logb 2 E * l) * (2 : ℝ) ^ ((chi K ξ + 1 / 40) * (l : ℝ)) * (2 : ℝ) ^ (ξ * C₁ / Real.log 2 * l) := by gcongr
    _ = _ := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring

end NonposCharge.Proofs.Apx
