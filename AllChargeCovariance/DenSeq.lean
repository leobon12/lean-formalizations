import AllChargeCovariance.DenCmp
import AllChargeCovariance.PulChart
import AllChargeCovariance.SkeCert

/-!
# The sequence of representations at a sequence of labels

`rep_one`: at the label `(z, j)`, `z ∈ cbox 0 3`, the field `h(z + 2^{-j}·) + q log 2^{-j}` in the chart `ψ_{p'}`, `p' = 2^j (p - z)`, is represented near `ψ_{p'}` of the preimage of `cbox 0 4`, and `M^h` at the
label is the pulled-back metric of the representing field. `exists_reps`: along a sequence of labels this gives `Reps`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Den

attribute [local instance] cylinder

variable {d : ℕ}

/-- The pole seen from the label. -/
def pl (p z : Space d) (j : ℕ) : Space d := ((2 : ℝ) ^ (-(j : ℝ)))⁻¹ • (p - z)

/-- A set seen from the label. -/
def seen (z : Space d) (j : ℕ) (W : Set (Space d)) : Set (Space d) := (fun x => z + (2 : ℝ) ^ (-(j : ℝ)) • x) ⁻¹' W

theorem isCompact_seen (z : Space d) (j : ℕ) {W : Set (Space d)} (hW : IsCompact W) : IsCompact (seen z j W) :=
  ((Homeomorph.smulOfNeZero _ (tpos (-(j : ℝ))).ne').trans (Homeomorph.addLeft z)).isCompact_preimage.2 hW

theorem pole_dist (hd : 0 < d) {p z : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) (hz : z ∈ cbox (0 : Space d) 3) : 1 ≤ ‖p - z‖ := by
  have h : p ∉ cbox (0 : Space d) 4 := fun h => Cha.cbox_subset_away hd hp h rfl
  have h' : ∃ i, 4 < |p i - (0 : Space d) i| := by
    by_contra! hno; exact h hno
  obtain ⟨i, hi⟩ := h'
  have h1 := hz i
  have h2 : |(p - z) i| ≤ ‖p - z‖ := PiLp.norm_apply_le (p - z) i
  have h3 := abs_sub_le (p i) (z i) ((0 : Space d) i)
  have h4 : (p - z) i = p i - z i := rfl
  rw [h4] at h2; linarith

theorem pl_norm (hd : 0 < d) {p z : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) (hz : z ∈ cbox (0 : Space d) 3) (j : ℕ) : (2 : ℝ) ^ j ≤ ‖pl p z j‖ := by
  have h0 := tpos (-(j : ℝ))
  have e : ((2 : ℝ) ^ (-(j : ℝ)))⁻¹ = 2 ^ j := by rw [Real.rpow_neg two_pos.le, inv_inv, Real.rpow_natCast]
  rw [pl, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) (pole_dist hd hp hz)

theorem pl_ne (hd : 0 < d) {p z : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) (hz : z ∈ cbox (0 : Space d) 3) (j : ℕ) : pl p z j ≠ 0 := fun h => by
  have h1 := pl_norm hd hp hz j
  rw [h, norm_zero] at h1
  exact absurd h1 (not_le.2 (by positivity))

theorem seen_away (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) (z : Space d) (j : ℕ) : seen z j (cbox 0 4) ⊆ Cha.away (pl p z j) := fun x hx e => by
  have h1 := Cha.cbox_subset_away hd hp hx
  refine h1 ?_
  have h2 : x = pl p z j := e
  change z + (2 : ℝ) ^ (-(j : ℝ)) • x = p
  rw [h2, pl, smul_smul, mul_inv_cancel₀ (tpos _).ne', one_smul, add_sub_cancel]

theorem seen_grow {z : ℕ → Space d} (hz : ∀ k, z k ∈ cbox (0 : Space d) 3) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {V : Set (Space d)} (hV : IsCompact V) :
    ∀ᶠ k in atTop, V ⊆ seen (z k) (j k) (cbox 0 4) := by
  obtain ⟨m, hm⟩ := hV.isBounded.exists_norm_le
  have h1 : Tendsto (fun k => (1 / 2 : ℝ) ^ (j k) * (|m| + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp hj).mul_const (|m| + 1)
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with k hk x hx i
  have e : (2 : ℝ) ^ (-(j k : ℝ)) = (1 / 2) ^ j k := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  have h2 := hz k i
  have h3 : |x i| ≤ |m| + 1 := (PiLp.norm_apply_le x i).trans ((hm x hx).trans ((le_abs_self m).trans (by linarith)))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, e] at h2 ⊢
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ j k)]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j k)
  linarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem isField_h (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : IsWholeSpaceField (E := Space d) S.h P :=
  (ST.isWholeSpaceField_iff_LGF _ _).2 (S.isNormalizedLGF_h hd).1

omit [NeZero d] in
theorem isField_zf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsWholeSpaceField (E := Space d) h P) (q : ℝ) (z : Space d) (j : ℕ) :
    IsWholeSpaceField (E := Space d) (fun ω => zf q (h ω) z j) P :=
  (ST.isWholeSpaceField_iff_LGF _ _).2 ((((ST.isWholeSpaceField_iff_LGF _ _).1 hh).affineComp (tpos _) z).addConst measurable_const)

/-- One label. -/
theorem rep_one (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp0 : p ≠ 0) (hp : 64 * (d : ℝ) ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp0 P S.Hfine M) {z : Space d} (hz : z ∈ cbox (0 : Space d) 3) (j : ℕ) (hp' : pl p z j ≠ 0) :
    ∃ (N : Opens (Space d)) (u : C(Space d, ℝ)) (Q : Measure (Ω × Distribution d)) (c : Ω × Distribution d → ℝ), seen z j (cbox 0 4) ⊆ N ∧ N ≤ Cha.away (pl p z j) ∧
      (∀ y ∈ Glu.img (Cha.chart hp') N, u y = Real.log ((Cha.chart hp').symm.lam y)) ∧ IsProbabilityMeasure Q ∧ MeasurePreserving Prod.fst Q P ∧ IsWholeSpaceField (E := Space d) Prod.snd Q ∧
      Pul.IsRep (charge K ξ) (Cha.chart hp') N P (fun ω => zf (charge K ξ) (S.h ω) z j) Q Prod.fst (fun ω => ω.2 + Distribution.ofFun ⊤ (fun y => c ω + charge K ξ * u y) volume ⊤) ∧
      ∀ᵐ ω ∂Q, affMet 1 (twoPow (-(j : ℝ))) z (weylMet (M ω.1) fun x => Real.exp (ξ * S.G ω.1 x)) =
        Pul.pull (Cha.psi (pl p z j)) (seen z j (Ske.win d)) (X (ω.2 + Distribution.ofFun ⊤ (fun y => c ω + charge K ξ * u y) volume ⊤)).toExtMetric := by
  have := S.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  have hηA := Ske.isAdmissible_Hfine hd S
  have hA := Cha.isPreconnected_away (by omega : 2 ≤ d)
  have hzp : z ≠ p := fun e => by have := pole_dist hd0 hp hz; rw [e, sub_self, norm_zero] at this; linarith
  have hMh := T.weyl (Cha.chart hp0) (hA p) Ske.isCompact_win (Ske.win_sub_away hd0 hp) P _ hηA S.G (Glo12.measurable_G S) M hM
  have hhA : IsAdmissible (E := Space d) S.h P := (ST.isAdmissible_iff_LGF _ _).2 (isLGF_h hd S)
  have hMz := T.zoom_chart (by omega) hp0 hzp (twoPow (-(j : ℝ))) hp' Ske.isCompact_win (fun h => Ske.win_sub_away hd0 hp h rfl) P S.h hhA _ hMh
  obtain ⟨N, u, hWN, hNU, hu, H⟩ := T.exists_rep_whole (Cha.chart hp') (hA _) (isCompact_seen z j (NonposCharge.isCompact_cbox 0 4)) (seen_away hd0 hp z j)
  obtain ⟨Q, c, hQ, hdes, hG, -, hrep⟩ := H P _ (isField_zf (isField_h hd S) (charge K ξ) z j)
  refine ⟨N, u, Q, c, hWN, hNU, hu, hQ, hdes.1, hG, hrep, ?_⟩
  exact hMz N ((preimage_mono (cbox_mono 0 (by norm_num))).trans hWN) hNU Q Prod.fst _ hrep

/-- A sequence of labels. -/
theorem exists_reps (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp0 : p ≠ 0) (hp : 64 * (d : ℝ) ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp0 P S.Hfine M) {z : ℕ → Space d} (hz : ∀ k, z k ∈ cbox (0 : Space d) 3) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    ∃ (hp' : ∀ k, pl p (z k) (j k) ≠ 0) (N : ℕ → Opens (Space d)) (u : ℕ → C(Space d, ℝ)) (Q : ℕ → Measure (Ω × Distribution d)) (c : ℕ → Ω × Distribution d → ℝ),
      (∀ k, IsProbabilityMeasure (Q k)) ∧ (∀ k, MeasurePreserving Prod.fst (Q k) P) ∧ (∀ k, IsWholeSpaceField (E := Space d) Prod.snd (Q k)) ∧
      Reps (charge K ξ) hp' N u (fun _ => P) (fun k ω => zf (charge K ξ) (S.h ω) (z k) (j k)) Q c ∧
      ∀ k, ∀ᵐ ω ∂Q k, affMet 1 (twoPow (-(j k : ℝ))) (z k) (weylMet (M ω.1) fun x => Real.exp (ξ * S.G ω.1 x)) =
        Pul.pull (Cha.psi (pl p (z k) (j k))) (seen (z k) (j k) (Ske.win d)) (X (ω.2 + Distribution.ofFun ⊤ (fun y => c k ω + charge K ξ * u k y) volume ⊤)).toExtMetric := by
  have hd0 : 0 < d := by omega
  have hp' : ∀ k, pl p (z k) (j k) ≠ 0 := fun k => pl_ne hd0 hp (hz k) (j k)
  choose N u Q c h1 h2 h3 h4 h5 h6 h7 h8 using fun k => rep_one hd T S hp0 hp hM (hz k) (j k) (hp' k)
  refine ⟨hp', N, u, Q, c, h4, h5, h6, ⟨?_, h2, fun V hV => (seen_grow hz hj hV).mono fun k hk => hk.trans (h1 k), h3, fun k => isField_zf (isField_h hd S) _ _ _, h7⟩, h8⟩
  exact tendsto_atTop_mono (fun k => pl_norm hd0 hp (hz k) (j k)) ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hj)

end AllChargeCovariance.Den
