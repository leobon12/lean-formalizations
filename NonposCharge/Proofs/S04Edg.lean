import NonposCharge.Proofs.S04EdgSim
import NonposCharge.Proofs.S16TilTwo
import NonposCharge.Proofs.S04Law

/-!
# Lemma 4.7 (`lem:edges`): moments and locality of the costs of the edges

Both kinds of edges are treated together: the pair `X^k_z`, `X^{k+j}_{z'}`, `j ∈ {0,1}`, with `2ℓ₀ 2^{-k} ≤ |z - z'| ≤ 4ℓ₀ 2^{-k}`. After the similarity `x ↦ 2^k (x - z)` Lemma 4.5
applies with `r = p/2`, `u = p`, and then Lemma 4.2(c) with `ℓ₊ = 5ℓ₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd LAdj)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S04Edg

variable {d : ℕ}

/-! ### Geometry -/

theorem norm_vtx_level (hd : 3 ≤ d) (k : ℕ) {n n' : Zd d} (h : LAdj n n') : ‖vtx k n' - vtx k n‖ = 4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) := by
  have h0 := ellZero_pos hd
  have hs : 0 < 4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) := mul_pos (by linarith) (scale_pos _)
  have h1 : ∀ i, |n i - n' i| * |n i - n' i| = |n i - n' i| := fun i => by
    have h2 : |n i - n' i| ≤ 1 := (Finset.single_le_sum (f := fun i => |n i - n' i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h.le
    have h3 := abs_nonneg (n i - n' i)
    generalize |n i - n' i| = a at h2 h3
    interval_cases a <;> rfl
  have h4 : ∑ i, ((n' i : ℝ) - n i) ^ 2 = 1 := by
    have : ∀ i, ((n' i : ℝ) - n i) ^ 2 = ((|n i - n' i| : ℤ) : ℝ) := fun i => by
      rw [← h1 i, abs_mul_abs_self]; push_cast; ring
    simp only [this]
    exact_mod_cast h
  rw [EuclideanSpace.norm_eq]
  have h5 : ∀ i, ‖(vtx k n' - vtx k n) i‖ ^ 2 = (4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ))) ^ 2 * ((n' i : ℝ) - n i) ^ 2 := fun i => by
    rw [PiLp.sub_apply, vtx, vtx, HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply, Real.norm_eq_abs, sq_abs, meshL]; ring
  simp only [h5]
  rw [← Finset.mul_sum, h4, mul_one, Real.sqrt_sq hs.le]

theorem norm_vtx_child (hd : 3 ≤ d) (k : ℕ) (n : Zd d) : ‖vtx (k + 1) (child n) - vtx k n‖ = 2 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) := by
  have h0 := ellZero_pos hd
  have hs := scale_pos (-(k : ℝ))
  have e : meshL d * (2 : ℝ) ^ (-(k : ℝ) - 1) = 2 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, meshL]; ring
  rw [vtx_child, add_sub_cancel_left, norm_smul, HigherDimLFPP.Lower.norm_e₁ (by omega), mul_one, e, Real.norm_of_nonneg (by positivity)]

theorem rOne_large (hd : 3 ≤ d) : 4 * ellZero d + 1 ≤ rOne d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd1
  have h2 : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have h3 : (d : ℝ) ^ 2 ≤ Real.sqrt d * d ^ 2 := le_mul_of_one_le_left (by positivity) h1
  unfold rOne ellZero rZero
  nlinarith

theorem twentyFour_le (hd : 3 ≤ d) : 24 ≤ ellZero d := by
  have hd1 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ellZero; linarith

theorem ball_sub_cbox (hd : 3 ≤ d) {z z' : Space d} {r ρ : ℝ} (hr : 0 ≤ r) (h : ‖z' - z‖ ≤ 4 * ellZero d * r) (hρ : ρ ≤ r) :
    Metric.closedBall z' ρ ⊆ cbox z (rOne d * r) := fun w hw => by
  rw [mem_closedBall_iff_norm] at hw
  refine mem_cbox_of_norm_le ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub w z' z
  have h2 := mul_le_mul_of_nonneg_right (rOne_large hd) hr
  linarith

theorem meshBall_sub (hd : 3 ≤ d) {k k' : ℕ} (hkk : k ≤ k') {n n' : Zd d} (h : ‖vtx k' n' - vtx k n‖ ≤ 4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ))) :
    meshBall k' n' ⊆ cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ))) := by
  refine ball_sub_cbox hd (scale_pos _).le h ?_
  have h1 := scale_le (s := (k : ℝ)) (t := k') (by exact_mod_cast hkk)
  have h2 := scale_pos (-(k' : ℝ))
  unfold rhoZero; linarith

theorem image_cbox (z : Space d) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (fun u => z + r • LinearIsometryEquiv.refl ℝ (Space d) u) '' cbox 0 a = cbox z (a * r) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    have h := hu i
    simp only [PiLp.zero_apply, sub_zero] at h
    simp only [LinearIsometryEquiv.coe_refl, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h hr.le
  · intro hw
    refine ⟨resc z r w, fun i => ?_, resc_inv z hr w⟩
    have h := hw i
    simp only [resc, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
    rwa [inv_mul_le_iff₀ hr, mul_comm r a]

theorem momNorm_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {u : ℝ} (hu : 0 < u) {c : ℝ≥0∞} (hc : c ≠ ∞) (X : Ω → ℝ≥0∞) :
    momNorm P u (fun ω => c * X ω) = c * momNorm P u X := by
  simp only [momNorm, ENNReal.mul_rpow_of_nonneg _ _ hu.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hu.le hc), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hu.ne', ENNReal.rpow_one]

theorem momNorm_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : ℝ} {X Y : Ω → ℝ≥0∞} (h : X =ᵐ[P] Y) : momNorm P u X = momNorm P u Y := by
  rw [momNorm, momNorm, lintegral_congr_ae (h.mono fun ω hω => by rw [hω])]

/-! ### The moment bound -/

variable [NeZero d]

/-- Level zero: Lemma 4.5 with `r = p/2`, `u = p`, and Lemma 4.2(c) with `ℓ₊ = 5ℓ₀`. -/
theorem level_zero_bound (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (j : ℕ), j ≤ 1 → (j : ℝ≥0) ≤ t → ∀ c : Space d,
      2 * ellZero d ≤ ‖c‖ → ‖c‖ ≤ 4 * ellZero d → ∀ X Y : Ω → Space d, Measurable X → Measurable Y →
        S.HasLawGivenNoise (fun ω => (X ω, Y ω)) (fun ω => (ProbabilityTheory.cond (S.mu ξ 0 t ω) (Metric.closedBall 0 rhoZero)).prod
          (ProbabilityTheory.cond (S.mu ξ j t ω) (Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-(j : ℝ)))))) →
        momNorm P (pPar ξ / 2) (fun ω => weightedDistanceIn ξ (S.sharp t ω) (cbox 0 (rOne d)) (X ω) (Y ω)) ≤ ENNReal.ofReal C * S.A ξ t := by
  have hp := pPar_pos hξ
  have h0 := ellZero_pos hd
  have h24 := twentyFour_le hd
  obtain ⟨C₁, hC₁, h₁⟩ := two_point_tilting hd K hξ hq (half_pos hp) (half_lt_self hp)
  obtain ⟨C₂, hC₂, h₂⟩ := (inserted_distance_comparison.{0, 0, _, 0} hd K hξ hq).2.2.1 (5 * ellZero d) (by linarith)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {Ω _ P} S t j hj hjt c hc hc' X Y hX hY hL => ?_⟩
  have hρj : rhoZero * (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 16 := by
    have := scale_le (s := 0) (t := j) j.cast_nonneg
    rw [neg_zero, Real.rpow_zero] at this
    unfold rhoZero; linarith
  have hdist : ∀ x ∈ Metric.closedBall (0 : Space d) rhoZero, ∀ y ∈ Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-(j : ℝ))),
      ellZero d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 5 * ellZero d := fun x hx y hy => by
    rw [mem_closedBall_iff_norm, sub_zero] at hx
    rw [mem_closedBall_iff_norm] at hy
    unfold rhoZero at hx
    have a1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have a2 : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by simpa using norm_add_le (y - c) c
    have a3 : ‖c‖ ≤ ‖y - c‖ + ‖y‖ := by rw [norm_sub_rev]; simpa using norm_add_le (c - y) y
    have a4 : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]; simpa using norm_add_le (y - x) x
    constructor <;> linarith
  have hsub : Metric.closedBall (0 : Space d) rhoZero ∪ Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-(j : ℝ))) ⊆ cbox 0 (rOne d) := by
    have e : cbox (0 : Space d) (rOne d) = cbox 0 (rOne d * 1) := by rw [mul_one]
    rw [e]
    exact union_subset (ball_sub_cbox hd zero_le_one (by rw [sub_zero, norm_zero]; linarith) (by norm_num [rhoZero]))
      (ball_sub_cbox hd zero_le_one (by rwa [sub_zero, mul_one]) (by linarith))
  refine (h₁ S t j hj hjt 0 c _ _ (cbox 0 (rOne d)) rfl rfl (fun x hx y hy => by linarith [(hdist x hx y hy).1])
    (HigherDimLQGMetric.DGZ.isCompact_cbox _ _) (PositiveQMetric.convex_cbox' _ _) hsub X Y hX hY hL).trans ?_
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  refine mul_le_mul' le_rfl (iSup₂_le fun x hx => iSup₂_le fun y hy => h₂ S t x y _ (hdist x hx y hy).1 (hdist x hx y hy).2 fun w hw i => ?_)
  have h3 : |x i| ≤ 1 := by
    rw [mem_closedBall_iff_norm, sub_zero] at hx
    have := (PiLp.norm_apply_le x i).trans hx
    rw [Real.norm_eq_abs] at this
    unfold rhoZero at this; linarith
  have h4 := hw i
  rw [mul_div_assoc, div_self h0.ne', mul_one] at h4
  have h5 := abs_add_le (w i - x i) (x i)
  rw [sub_add_cancel] at h5
  rw [PiLp.zero_apply, sub_zero, rOne]
  linarith

/-- The moment bound for both kinds of edges. -/
theorem edge_bound (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (t : ℝ≥0) (k j : ℕ), j ≤ 1 →
      ((k + j : ℕ) : ℝ≥0) ≤ t → ∀ n n' : Zd d, (k, n) ≠ (k + j, n') → 2 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) ≤ ‖vtx (k + j) n' - vtx k n‖ →
        ‖vtx (k + j) n' - vtx k n‖ ≤ 4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) →
        momNorm P (pPar ξ / 2) (fun ω => weightedDistanceIn ξ (fun x => S.H k t x ω) (cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ))))
          (X.pt t k n ω) (X.pt t (k + j) n' ω)) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(k : ℝ))) * S.A ξ (t - k) := by
  obtain ⟨C, hC, h⟩ := level_zero_bound hd K hξ hq
  refine ⟨C, hC, fun {Ω _ P S} X t k j hj hjt n n' hne hlo hhi => ?_⟩
  have hp := pPar_pos hξ
  have hkt : (k : ℝ≥0) ≤ t := le_trans (by exact_mod_cast Nat.le_add_right k j) hjt
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  obtain ⟨S', hσ, hS'⟩ := exists_scaled_setup S k t (vtx k n)
  have hr := scale_pos (-(k : ℝ))
  have h0 := hS' 0 hkt
  have h1 := hS' j hjt
  set z := vtx k n with hz
  set r := (2 : ℝ) ^ (-(k : ℝ)) with hrdef
  have hm := measurable_resc z r
  have hball0 : ∀ᵐ ω ∂P, (ProbabilityTheory.cond (S.mu ξ k t ω) (meshBall k n)).map (resc z r) =
      ProbabilityTheory.cond (S'.mu ξ 0 (t - k) ω) (Metric.closedBall 0 rhoZero) := by
    filter_upwards [h0] with ω hω
    have h2 := cond_mu_scaled S S' ξ (j := 0) hkt hω z
    have e1 : resc z r z = 0 := by rw [resc, sub_self, smul_zero]
    rw [← hrdef, e1, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h2
    exact h2
  have hlaw : S'.HasLawGivenNoise (fun ω => (resc z r (X.pt t k n ω), resc z r (X.pt t (k + j) n' ω)))
      (fun ω => (ProbabilityTheory.cond (S'.mu ξ 0 (t - k) ω) (Metric.closedBall 0 rhoZero)).prod
        (ProbabilityTheory.cond (S'.mu ξ j (t - k) ω) (Metric.closedBall (resc z r (vtx (k + j) n')) (rhoZero * (2 : ℝ) ^ (-(j : ℝ)))))) := by
    refine hasLaw_scaled S S' hσ (hm.prodMap hm) (X.hasLawGivenNoise_pair t hkt hjt n n' hne) ?_
    filter_upwards [hball0, h1] with ω hω0 hω1
    rw [← Measure.map_prod_map _ _ hm hm, hω0]
    congr 1
    exact cond_mu_scaled S S' ξ hjt hω1 (vtx (k + j) n')
  have hc : ‖resc z r (vtx (k + j) n')‖ = r⁻¹ * ‖vtx (k + j) n' - z‖ := by rw [resc, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  have hjt' : (j : ℝ≥0) ≤ t - k := by
    refine le_tsub_of_add_le_left ?_
    exact_mod_cast hjt
  have h3 := h S' (t - k) j hj hjt' (resc z r (vtx (k + j) n')) (by rw [hc, le_inv_mul_iff₀ hr, mul_comm]; exact hlo)
    (by rw [hc, inv_mul_le_iff₀ hr, mul_comm r]; exact hhi) _ _ (hm.comp (X.measurable_pt t k n)) (hm.comp (X.measurable_pt t (k + j) n')) hlaw
  have hD : (fun ω => weightedDistanceIn ξ (fun x => S.H k t x ω) (cbox z (rOne d * r)) (X.pt t k n ω) (X.pt t (k + j) n' ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal r * weightedDistanceIn ξ (S'.sharp (t - k) ω) (cbox 0 (rOne d)) (resc z r (X.pt t k n ω)) (resc z r (X.pt t (k + j) n' ω)) := by
    filter_upwards [h0] with ω hω
    have h4 := weightedDistanceIn_sim ξ (S.continuous_H hkt' ω) (LinearIsometryEquiv.refl ℝ (Space d)) z hr (cbox 0 (rOne d))
      (resc z r (X.pt t k n ω)) (resc z r (X.pt t (k + j) n' ω))
    rw [image_cbox z hr] at h4
    simp only [LinearIsometryEquiv.coe_refl, id_eq, resc_inv z hr] at h4
    rw [h4]
    congr 2
    funext y
    have h5 := hω y
    rw [Nat.cast_zero] at h5
    exact h5
  rw [momNorm_congr hD, momNorm_const_mul P (half_pos hp) ENNReal.ofReal_ne_top, Setup_A_eq hd hξ S S' (t - k), mul_comm C, ENNReal.ofReal_mul hr.le, mul_assoc]
  exact mul_le_mul' le_rfl h3

end NonposCharge.Proofs.S04Edg

namespace NonposCharge.Proofs

open S04Edg

variable {d : ℕ} [NeZero d]

/-- **Lemma 4.7** (`lem:edges`). -/
theorem edge_moments (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
      (t : ℝ≥0) (k : ℕ) (n : Zd d),
      (∀ n' : Zd d, LAdj n n' → (k : ℝ≥0) ≤ t →
        momNorm P (pPar ξ / 2) (X.levelCost t k n n') ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(k : ℝ))) * S.A ξ (t - k) ∧
        Measurable[noiseBlockSigma P S.W (noiseBox {vtx k n} (C * (2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-(t : ℝ)))
            ((2 : ℝ) ^ (-(k : ℝ)))) ⊔ MeasurableSpace.comap (X.unif k n) inferInstance ⊔
            MeasurableSpace.comap (X.unif k n') inferInstance] (X.levelCost t k n n')) ∧
      ((k : ℝ≥0) + 1 ≤ t →
        momNorm P (pPar ξ / 2) (X.interCost t k n) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(k : ℝ))) * S.A ξ (t - k) ∧
        Measurable[noiseBlockSigma P S.W (noiseBox {vtx k n} (C * (2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-(t : ℝ)))
            ((2 : ℝ) ^ (-(k : ℝ)))) ⊔ MeasurableSpace.comap (X.unif k n) inferInstance ⊔
            MeasurableSpace.comap (X.unif (k + 1) (child n)) inferInstance] (X.interCost t k n)) := by
  obtain ⟨C₁, hC₁, h⟩ := edge_bound hd K hξ hq
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have h0 := ellZero_pos hd
  have hR1 : 0 < rOne d := by linarith [rOne_large hd]
  have hs := Real.sqrt_nonneg (d : ℝ)
  refine ⟨C₁ + (Real.sqrt d * rOne d + R), by positivity, fun {Ω _ P S} X t k n => ?_⟩
  have hr := scale_pos (-(k : ℝ))
  have hle : ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(k : ℝ))) ≤ ENNReal.ofReal ((C₁ + (Real.sqrt d * rOne d + R)) * (2 : ℝ) ^ (-(k : ℝ))) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hs hR1.le]) hr.le)
  have hrad : Real.sqrt d * (rOne d * (2 : ℝ) ^ (-(k : ℝ))) + R * (2 : ℝ) ^ (-(k : ℝ)) ≤ (C₁ + (Real.sqrt d * rOne d + R)) * (2 : ℝ) ^ (-(k : ℝ)) := by
    linarith [mul_pos hC₁ hr]
  have hself : meshBall k n ⊆ cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ))) :=
    meshBall_sub hd le_rfl (by rw [sub_self, norm_zero]; positivity)
  constructor
  · intro n' hn hkt
    have hN := norm_vtx_level hd k hn
    have hne : (k, n) ≠ (k + 0, n') := fun he => by
      have : n = n' := congrArg Prod.snd he
      subst this
      simp [LAdj] at hn
    exact ⟨(h X t k 0 zero_le_one hkt n n' hne (by rw [Nat.add_zero, hN]; gcongr; norm_num) hN.le).trans (mul_le_mul' hle le_rfl),
      measurable_edge hd hξ X hR le_rfl hkt n n' (mul_pos hR1 hr) hself (meshBall_sub hd le_rfl hN.le) hrad⟩
  · intro hkt
    have hkt' : ((k + 1 : ℕ) : ℝ≥0) ≤ t := by exact_mod_cast hkt
    have hN := norm_vtx_child hd k n
    have hN' : ‖vtx (k + 1) (child n) - vtx k n‖ ≤ 4 * ellZero d * (2 : ℝ) ^ (-(k : ℝ)) := by rw [hN]; gcongr; norm_num
    exact ⟨(h X t k 1 le_rfl hkt' n (child n) (fun he => by simpa using congrArg Prod.fst he) hN.ge hN').trans (mul_le_mul' hle le_rfl),
      measurable_edge hd hξ X hR (Nat.le_succ k) hkt' n (child n) (mul_pos hR1 hr) hself (meshBall_sub hd (Nat.le_succ k) hN') hrad⟩

end NonposCharge.Proofs
