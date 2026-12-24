import AlmostSureLFPP.MdnTight
import AlmostSureLFPP.SkelB3
import AlmostSureLFPP.OrtCurve
import AlmostSureLFPP.JonMain

/-!
# C0u: change from any normalizer to the median

* `le_cross`, `cross_le`: the crossing cost of `{s ≤ |x| ≤ 2s}` from the lower bound for curves of diameter `≥ ℓ`, `ℓ ≤ s` (B5l), and from a connection of two small cubes, one in `Q_s`, one outside `Q_{2s}` (B4a).
* `pkg_smul`: the package for `(D, cT)` from the package for `(D,T)`, constant `ΛK` for `1/K ≤ c ≤ K`.
* `med_comp`: median and normalizer are comparable at the depths `≥ v₁ vk ρ₀`.
* `main_b : StB4a d → StB5u d → StB5l d → StC0u d`.

**B5 (a) is not enough**: it is about curves of diameter `≥ 1/4`, but a crossing of `{s ≤ |x| ≤ 2s}`, `s < 1/(100√d)`, may have diameter `s`. So `StB5l` is used, for a level `j` with `2^{-j} ≤ s`; and `StB5u` bounds the sum of the units in `StB4a`. Both belong to the step B5.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mdn
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### The crossing cost of a small shell -/

theorem eucCont_pathMet (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) := fun _ _ _ hP _ => (pathMet_isLocallyRegular ψ φ).continuous_val.comp_continuousOn hP.2

theorem le_cross {ψ ℓ m s : ℝ} (hs : 0 < s) (hs1 : 2 * s ≤ 1) (hℓ : ℓ ≤ s) {φ : C(Space d, ℝ)} (h : LongGE (pathMet ψ φ) 1 ℓ m) : ENNReal.ofReal m ≤ crossT (pathMet ψ φ) s (2 * s) := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  by_contra hlt
  rw [not_le, ← (pathMet ψ φ).internal_univ (pathMet_isLength ψ φ) x y] at hlt
  obtain ⟨Q, a, b, hQ, hQa, hQb, -, hl⟩ := Jon.exists_curve (G := pathMet ψ φ) (V := univ) (x := x) (y := y) hlt
  obtain ⟨u, v, hau, huv, hvb, hA⟩ := Ort.exists_arm (eucCont_pathMet ψ φ) hs hQ (ne_top_of_lt hl) ((Ort.mem_cbox_iff hs.le).1 (hQa ▸ hx)) ((Ort.mem_lsph_iff (by linarith)).1 (hQb ▸ hy)).ge
  refine absurd (h Q u v ⟨hA.curve, hA.finite, fun t ht i => ((hA.mapsTo ht).1 i).trans hs1⟩ ⟨u, left_mem_Icc.2 huv.le, v, right_mem_Icc.2 huv.le, fun hw => ?_⟩) (not_le.2 ((Bind.len_mono _ Q hau hvb).trans_lt hl))
  obtain ⟨i, hi⟩ := (NonposCharge.mem_lsph_iff.1 hA.right).2
  have h1 := hw i
  have h2 := hA.left.1 i
  simp only [PiLp.zero_apply, sub_zero] at h2 hi
  have h3 := abs_sub_abs_le_abs_sub (Q v i) (Q u i)
  rw [hi] at h3
  linarith

/-- `(3s, 0, …, 0)` -/
def farPt (d : ℕ) (s : ℝ) : Space d := WithLp.toLp 2 fun i => if i.1 = 0 then 3 * s else 0

theorem cross_le (hd : 0 < d) {ψ s : ℝ} (hs : 0 < s) {φ : C(Space d, ℝ)} {U : Set (Space d)} {H : ℝ≥0∞} (h : intSetDist (pathMet ψ φ) U (cbox 0 (s / 2)) (cbox (farPt d s) (s / 2)) ≤ H) : crossT (pathMet ψ φ) s (2 * s) ≤ H := by
  refine le_trans (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_) h
  refine (crossT_le_of_length (pathMet_isLocallyRegular ψ φ).isLength (pathMet_isLocallyRegular ψ φ).continuous_val hs (by linarith) (x := x) (y := y) (fun i => (hx i).trans (by linarith)) fun hy' => ?_).trans
    (edist_le_internalEDist ((pathMet ψ φ).pt '' U) ((pathMet ψ φ).pt x) ((pathMet ψ φ).pt y))
  have h1 := hy ⟨0, hd⟩
  have h2 := hy' ⟨0, hd⟩
  simp only [farPt, ite_true, PiLp.zero_apply, sub_zero] at h1 h2
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

/-! ### The package in another unit -/

theorem MixedContact.scale {F G : ExtMetric (Space d)} {κ κ' C C' r ρ : ℝ} {z : Space d} (h : MixedContact F G κ z r C ρ) (hC0 : 0 ≤ C) (hC : C ≤ C') (hκ : C * κ ≤ C' * κ') : MixedContact F G κ' z r C' ρ := fun P a b A a' b' h1 h2 => by
  refine (h P a b A a' b' h1 h2).trans ?_
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (hC0.trans hC)]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _) (mul_le_mul_left (ENNReal.ofReal_le_ofReal hκ) _)

theorem intSetDist_smul (c : PosReal) (F : ExtMetric (Space d)) (S A B : Set (Space d)) : intSetDist (smulMet c F) S A B = ENNReal.ofReal c * intSetDist F S A B := by
  rw [smulMet, intSetDist_aff, affE_one]; simp

theorem mixed_smul {F G : ExtMetric (Space d)} {c c' : PosReal} {κ s C ρ : ℝ} {w : Space d} : MixedContact (smulMet c F) (smulMet c' G) (c' / c * κ) w s C ρ ↔ MixedContact F G κ w s C ρ := by
  rw [smulMet, smulMet, mixedContact_aff, affE_one]; simp

theorem pkg_smul {D T : ExtMetric (Space d)} {Λ K ρ : ℝ} {c : PosReal} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (h1 : K⁻¹ ≤ c) (h2 : (c : ℝ) ≤ K) (h : PkgEv D T Λ ρ) : PkgEv D (smulMet c T) (Λ * K) ρ := by
  have hc : (0 : ℝ) < c := c.2
  have hΛK : Λ ≤ Λ * K := le_mul_of_one_le_right (by linarith) hK
  have h3 : (c : ℝ)⁻¹ ≤ K := inv_le_of_inv_le₀ (by linarith) h1
  have up : ∀ {x : ℝ≥0∞}, x ≤ ENNReal.ofReal Λ → ENNReal.ofReal c * x ≤ ENNReal.ofReal (Λ * K) := fun hx => by
    rw [mul_comm Λ K, ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) hx
  refine ⟨h.half_D.mono (by linarith) hΛK, ⟨?_, ?_, fun w hw w' hw' => ?_, contact_smul.2 (h.half_T.contact.mono hΛK)⟩, ?_, ?_⟩
  · rw [intSetDist_smul, mul_inv, mul_comm Λ⁻¹, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1) h.half_T.cross_lower
  · rw [intSetDist_smul]; exact up h.half_T.cross_upper
  · rw [intSetDist_smul]; exact up (h.half_T.solid w hw w' hw')
  · have e := (mixed_smul (c := 1) (c' := c)).2 h.toT
    rw [Nor.smulMet_one] at e
    refine MixedContact.scale e (by linarith) hΛK ?_
    rw [show ((1 : PosReal) : ℝ) = 1 from rfl, div_one, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  · have e := (mixed_smul (c := c) (c' := 1)).2 h.toD
    rw [Nor.smulMet_one] at e
    refine MixedContact.scale e (by linarith) hΛK ?_
    rw [show ((1 : PosReal) : ℝ) = 1 from rfl, one_div, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)

theorem pathMet_unit {ψ a b : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (hb : 0 < b) (φ : C(Space d, ℝ)) : pathMet ψ (nfld ψ b φ) = smulMet (toPos (a / b)) (pathMet ψ (nfld ψ a φ)) := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply, pathMet_nfld hψ hb, pathMet_nfld hψ ha, ← mul_assoc, coe_toPos (div_pos ha hb), ← ENNReal.ofReal_mul (div_pos ha hb).le]
  congr 2; field_simp

/-! ### The radii -/

theorem exists_rad {v₁ : ℝ} (hv : 1 ≤ v₁) (ρ : ℝ) : ∃ ρ' : ℝ, ρ ≤ ρ' ∧ vk ρ' = v₁ * vk ρ := by
  have h4 := four_le_vk ρ
  have h1 : (2 : ℝ) ^ vk ρ = 16 * max ρ 0 + 16 := Real.rpow_logb two_pos (by norm_num) (by positivity)
  have h2 : (2 : ℝ) ^ vk ρ ≤ (2 : ℝ) ^ (v₁ * vk ρ) := Real.rpow_le_rpow_of_exponent_le one_le_two (le_mul_of_one_le_left (by linarith) hv)
  have h3 : max ρ 0 ≤ ((2 : ℝ) ^ (v₁ * vk ρ) - 16) / 16 := by rw [le_div_iff₀ (by norm_num)]; linarith
  refine ⟨((2 : ℝ) ^ (v₁ * vk ρ) - 16) / 16, (le_max_left _ _).trans h3, ?_⟩
  rw [vk, max_eq_left ((le_max_right _ _).trans h3), show 16 * (((2 : ℝ) ^ (v₁ * vk ρ) - 16) / 16) + 16 = (2 : ℝ) ^ (v₁ * vk ρ) by ring, Real.logb_rpow two_pos (by norm_num)]

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem adm_mono (W : World (d := d) P) {o : Option (Mollifier d)} {ρ ρ' : ℝ} (h : W.Adm o ρ) (hρ : ρ ≤ ρ') : W.Adm o ρ' := by
  match W, o, h with
  | .field _ _, some _, h => exact Subset.trans h (Metric.closedBall_subset_closedBall hρ)
  | .noise _ _ _ _, none, _ => trivial
  | .noise _ _ _ _, some _, h => exact Subset.trans h (Metric.closedBall_subset_closedBall hρ)

/-- the median in terms of the normalized metric -/
theorem med_of_cross [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) {ψ s w m M : ℝ} (hψ : 0 < ψ) {a : Scale → ℝ} (ha : 0 < a (dep w)) (hM : 0 < M)
    (h : P {ω | ¬ (ENNReal.ofReal m ≤ crossT (W.T o ψ a w ω) s (2 * s) ∧ crossT (W.T o ψ a w ω) s (2 * s) ≤ ENNReal.ofReal M)} ≤ 4⁻¹) :
    a (dep w) * m ≤ W.med o ψ s (dep w) ∧ W.med o ψ s (dep w) ≤ a (dep w) * M := by
  have e : ∀ ω, crossT (lfppDist ψ (W.cut o (dep w) ω)) s (2 * s) = ENNReal.ofReal (a (dep w)) * crossT (W.T o ψ a w ω) s (2 * s) := fun ω => by
    have e1 : crossT (W.T o ψ a w ω) s (2 * s) = ENNReal.ofReal (a (dep w))⁻¹ * crossT (lfppDist ψ (W.cut o (dep w) ω)) s (2 * s) := by
      rw [show (W.T o ψ a w ω : Space d × Space d → ℝ≥0∞) = fun p => ENNReal.ofReal (a (dep w))⁻¹ * lfppDist ψ (W.cut o (dep w) ω) p from funext fun p => pathMet_nfld hψ ha _ p]
      exact setDist_mul _ (ENNReal.ofReal_pos.2 (inv_pos.2 ha)).ne' ENNReal.ofReal_ne_top _ _ _
    rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
  obtain ⟨h1, h2⟩ := med_mem (P := P) (X := fun ω => crossT (lfppDist ψ (W.cut o (dep w) ω)) s (2 * s)) (L := ENNReal.ofReal (a (dep w) * m)) (H := ENNReal.ofReal (a (dep w) * M)) (out_le h fun ω h' => by
    rw [e ω, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul ha.le]
    exact ⟨mul_le_mul_right h'.1 _, mul_le_mul_right h'.2 _⟩)
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (h2.trans_lt ENNReal.ofReal_lt_top).ne).1 h1, ENNReal.toReal_le_of_le_ofReal (by positivity) h2⟩

end

/-- **Median and normalizer are comparable** at the depths `v ≥ v₁ vk ρ₀` up to which the package holds. -/
theorem med_comp [NeZero d] (h4 : StB4a d) (h5u : StB5u d) (h5 : StB5l d) (hd : 2 ≤ d) (k : Option (NoiseKernel d)) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → ∀ Λ : ℝ, 1 ≤ Λ → ∃ K v₁ : ℝ, 1 ≤ K ∧ 1 ≤ v₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
        a (dep v) * K⁻¹ ≤ W.med o ψ s (dep v) ∧ W.med o ψ s (dep v) ≤ a (dep v) * K := by
  obtain ⟨p₁, hp₁, h4⟩ := h4 hd k
  obtain ⟨p₂, hp₂, h5u⟩ := h5u hd k
  obtain ⟨p₃, hp₃, h5⟩ := h5 hd k
  refine ⟨min p₁ (min p₂ p₃), by positivity, fun ψ q D s hψ hD hs hs' Λ hΛ => ?_⟩
  have hs1 : 2 * s ≤ 1 := by
    have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
    have h2 : 1 / (100 * √d) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  obtain ⟨n, H, va, -, hH, hva, h4⟩ := h4 ψ q D hD Λ (s / 2) (1 / 8) 0 univ {0, farPt d s} hΛ (by linarith) (by norm_num) isOpen_univ isConnected_univ (Set.toFinite _).isCompact (subset_univ _)
  obtain ⟨A₁, vu, hA₁, hvu, h5u⟩ := h5u ψ q D hD Λ hΛ
  obtain ⟨A₀, c, C, vl, hA₀, hc, hC, hvl, h5⟩ := h5 ψ q D hD Λ hΛ
  -- the level of the lower bound
  have ht : Tendsto (fun j : ℕ => C * 1 ^ d * (2 : ℝ) ^ (-(c * j))) atTop (𝓝 (C * 1 ^ d * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)))
  rw [mul_zero] at ht
  have hr : Tendsto (fun j : ℕ => (rad j : ℝ)) atTop (𝓝 0) := by
    simp only [rad_eq, one_mul]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := (((ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and (hr.eventually (Iio_mem_nhds hs))).and (eventually_ge_atTop 1)).exists
  set m : ℝ := (2 : ℝ) ^ (-(A₀ * j)) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos two_pos _
  set S : ℝ := (n + 1) * (A₁ * (2 : ℝ) ^ (A₁ * n)) with hS
  have hS0 : 0 < S := by positivity
  set K : ℝ := max 1 (max (H * S) m⁻¹) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨K, max (max va (max vu vl)) (4 * j + 2 * n), hK1, hva.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  have hvk := four_le_vk ρ₀
  have hv' : ∀ {x : ℝ}, x ≤ max (max va (max vu vl)) (4 * j + 2 * n) → x * vk ρ₀ ≤ v := fun hx => (mul_le_mul_of_nonneg_right hx (by linarith)).trans hv
  have hjn : 4 * (j : ℝ) + 2 * n ≤ v := by
    have h1 := hv' (le_max_right _ _)
    have h2 : (0 : ℝ) ≤ 4 * j + 2 * n := by positivity
    nlinarith
  have hF' : ∀ {p}, min p₁ (min p₂ p₃) ≤ p → W.Fam o ψ a D ρ₀ Λ p v := fun hp => hF.mono (by linarith) le_rfl hp le_rfl
  have e1 := h4 P W hW o ρ₀ a v (hF' (min_le_left _ _)) (hv' ((le_max_left _ _).trans (le_max_left _ _)))
  have e2 := h5u P W hW o ρ₀ a v (hF' ((min_le_right _ _).trans (min_le_left _ _))) (hv' ((le_max_left vu vl).trans ((le_max_right _ _).trans (le_max_left _ _))))
  have e3 := h5 P W hW o ρ₀ a v (hF' ((min_le_right _ _).trans (min_le_right _ _))) (hv' ((le_max_right vu vl).trans ((le_max_right _ _).trans (le_max_left _ _)))) j 1 hj3 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) le_rfl
  have hsum : ∑ i ∈ Finset.Icc 0 n, sT a v i ≤ S := by
    refine (Finset.sum_le_card_nsmul _ _ (A₁ * (2 : ℝ) ^ (A₁ * n)) fun i hi => ?_).trans (le_of_eq ?_)
    · have hin : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hi).2
      refine (e2 i (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hin (by linarith))) (by linarith))
    · rw [Nat.card_Icc, nsmul_eq_mul, hS]; push_cast; ring
  have key : P {ω | ¬ (ENNReal.ofReal K⁻¹ ≤ crossT (W.T o ψ a v ω) s (2 * s) ∧ crossT (W.T o ψ a v ω) s (2 * s) ≤ ENNReal.ofReal K)} ≤ 4⁻¹ := by
    have h8 : ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) = 4⁻¹ := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 8 + 1 / 8 : ℝ) = 4⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [← h8]
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add e1 (e3.trans (ENNReal.ofReal_le_ofReal hj1.le))))
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    refine hω ⟨(ENNReal.ofReal_le_ofReal ?_).trans (le_cross hs hs1 hj2.le hcon.2.2), (cross_le (by omega) hs (hcon.1 0 (by simp) _ (by simp)).2).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact inv_le_of_inv_le₀ hm0 ((le_max_right _ _).trans (le_max_right _ _))
    · exact (mul_le_mul_of_nonneg_left hsum hH.le).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact med_of_cross W o hψ (hF.nrm _) (by linarith) key

/-- **C0u**, from B4a, the two parts (u) and (l) of B5, and C0. -/
theorem main_b_of (d : ℕ) [NeZero d] (h4 : StB4a d) (h5u : StB5u d) (h5 : StB5l d) (h0 : StC0 d) : StC0u d := by
  intro hd k
  obtain ⟨p₀, hp₀, H⟩ := med_comp h4 h5u h5 hd k
  refine ⟨p₀, hp₀, fun ψ q D s hψ hD hs hs' p Λ _ hpp hΛ => ?_⟩
  obtain ⟨K, v₁, hK, hv₁, H⟩ := H ψ q D s hψ hD hs hs' Λ hΛ
  refine ⟨Λ * K, one_le_mul_of_one_le_of_one_le hΛ hK, ?_⟩
  intro Ω _ P _ W hW o a ρ v hS
  choose ρ' hρ hvk using fun n => exists_rad hv₁ (ρ n)
  have hpos : ∀ n ε, 0 < W.med (o n) ψ s ε := fun n => (h0 hd ψ s hs P W (o n) (ρ n) (hS.fam n).adm).1
  refine ⟨ρ', hS.top, ?_, fun n => ⟨adm_mono W (hS.fam n).adm (hρ n), hpos n, fun w hw => ?_⟩⟩
  · have := hS.rad.const_mul v₁
    rw [mul_zero] at this
    exact this.congr fun n => by rw [hvk, mul_div_assoc]
  · have h4 := four_le_vk (ρ n)
    have hw1 : v₁ * vk (ρ n) ≤ w := hvk n ▸ hw.1
    have hw2 : vk (ρ n) ≤ w := (le_mul_of_one_le_left (by linarith) hv₁).trans hw1
    have ha := (hS.fam n).nrm (dep w)
    have hm := hpos n (dep w)
    obtain ⟨h1, h2⟩ := H P W hW (o n) (ρ n) (a n) w ((hS.fam n).mono (by linarith) le_rfl hpp hw.2) hw1
    have hK0 : 0 < K := by linarith
    refine out_le ((hS.fam n).pkg w ⟨hw2, hw.2⟩) fun ω h' => ?_
    have e : W.T (o n) ψ (W.med (o n) ψ s) w ω = smulMet (toPos (a n (dep w) / W.med (o n) ψ s (dep w))) (W.T (o n) ψ (a n) w ω) := pathMet_unit hψ ha hm _
    rw [e]
    refine pkg_smul hΛ hK ?_ ?_ h'
    · rw [coe_toPos (div_pos ha hm), le_div_iff₀ hm, inv_mul_le_iff₀ hK0]; linarith
    · rw [coe_toPos (div_pos ha hm), div_le_iff₀ hm]
      rw [← div_eq_mul_inv, div_le_iff₀ hK0] at h1; linarith

/-- **C0u** from B4a and B5 only (C0 is `main_a`). -/
theorem main_b (d : ℕ) [NeZero d] (h4 : StB4a d) (h5u : StB5u d) (h5 : StB5l d) : StC0u d := main_b_of d h4 h5u h5 (main_a d)

end AlmostSureLFPP.Mdn
