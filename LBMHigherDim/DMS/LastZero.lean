import LBMHigherDim.DMS.Escape

/-!
# [DMS21]'s last-zero construction (block DMS)

Blueprint L5B, Theorem L5B.8(b). For `B̃ ∼ W`, `ℓ = sup{t : B̃_t + κt = 0}` and `Z_t = B̃_{ℓ+t} + κ(ℓ+t)`: with `B = −B̃`
(again Wiener, `map_negPath_realWienerLaw`), `X_u = B_u − κu = −(B̃_u + κu)` and `y = 0`, the last zero `ℓ` is the last
exit `ρ` of Lemma L5B.7, `Z = −X_{ρ+·}`, `τ_ε(Z) = ĝ − ρ` and `ϑ_{τ_ε} Z = ε − Ŷ`. So (C1), (C2) hold and (C3) is Lemma
L5B.7(b) with `A = 1`.

* `measurable_sSup_mem`: `w ↦ sup{u : F(w)_u ∈ K}` is measurable (closed `K`);
* `measurable_lastZeroDrift`, `measurable_postLastZero`, `measurable_lastExit`, `measurable_ghat`, `measurable_postY`;
* `ae_tendsto_drPath`: `W`-a.s. `X → −∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open BouRabeeGwynne

/-! ### Measurability of last times -/

theorem nnreal_sSup_of_not_bddAbove {A : Set ℝ≥0} (h : ¬ BddAbove A) : sSup A = 0 := by
  rw [← NNReal.coe_eq_zero, NNReal.coe_sSup]
  refine Real.sSup_of_not_bddAbove fun hb => h ?_
  obtain ⟨b, hb⟩ := hb
  exact ⟨b.toNNReal, fun u hu => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans u.2 (hb ⟨u, hu, rfl⟩))]
    exact hb ⟨u, hu, rfl⟩⟩

/-- **The last time in a closed set is measurable**: `w ↦ sup{u : F(w)_u ∈ K}` (junk `0` if the set is empty or
unbounded). -/
theorem measurable_sSup_mem {F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)} (hF : Measurable F) {K : Set ℝ} (hK : IsClosed K) :
    Measurable fun w => sSup {u : ℝ≥0 | F w u ∈ K} := by
  refine measurable_of_Ici fun c => ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hcpos : 0 < c := pos_iff_ne_zero.2 hc
  have hopen : ∀ a b : ℝ≥0, MeasurableSet {w : C(ℝ≥0, ℝ) | MapsTo (F w) (Icc a b) Kᶜ} := fun a b =>
    hF (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hK.isOpen_compl).measurableSet
  have e : (fun w => sSup {u : ℝ≥0 | F w u ∈ K}) ⁻¹' Ici c =
      (⋃ N : ℕ, ⋂ M : ℕ, {w | MapsTo (F w) (Icc (N : ℝ≥0) M) Kᶜ}) ∩
        ⋃ M : ℕ, {w | MapsTo (F w) (Icc c M) Kᶜ}ᶜ := by
    ext w
    set A := {u : ℝ≥0 | F w u ∈ K} with hA
    have hAcl : IsClosed A := hK.preimage (F w).continuous
    simp only [mem_preimage, mem_Ici, mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq, mem_compl_iff]
    constructor
    · intro hle
      change c ≤ sSup A at hle
      have hbdd : BddAbove A := by
        by_contra hb; rw [nnreal_sSup_of_not_bddAbove hb] at hle; exact hc (le_antisymm hle zero_le)
      have hne : A.Nonempty := by
        by_contra hn; rw [not_nonempty_iff_eq_empty] at hn; rw [hn, csSup_empty] at hle
        exact hc (le_antisymm hle zero_le)
      obtain ⟨B, hB⟩ := hbdd
      obtain ⟨N, hN⟩ := exists_nat_gt B
      obtain ⟨M, hM⟩ := exists_nat_ge (sSup A)
      refine ⟨⟨N, fun M' u hu huK => ?_⟩, ⟨M, fun hmaps => ?_⟩⟩
      · exact absurd (hB huK) (not_le.2 (lt_of_lt_of_le hN hu.1))
      · exact hmaps ⟨hle, hM⟩ (hAcl.csSup_mem hne ⟨B, hB⟩)
    · rintro ⟨⟨N, hN⟩, ⟨M, hM⟩⟩
      have hbdd : BddAbove A := ⟨N, fun u hu => by
        by_contra hlt
        exact hN (Nat.ceil u) ⟨(not_le.1 hlt).le, Nat.le_ceil u⟩ hu⟩
      simp only [MapsTo, not_forall, mem_compl_iff, not_not] at hM
      obtain ⟨u, hu, huK⟩ := hM
      exact hu.1.trans (le_csSup hbdd huK)
  rw [e]
  exact (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun M => hopen _ _).inter
    (MeasurableSet.iUnion fun M => (hopen _ _).compl)

/-- `t ↦ w_t + κt`. -/
def plusDrift (κ : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => w t + κ * t, by fun_prop⟩

theorem measurable_plusDrift (κ : ℝ) : Measurable (plusDrift κ) :=
  ContinuousMap.measurable_iff_eval.2 fun u => (ContinuousMap.measurable_eval u).add measurable_const

theorem measurable_lastZeroDrift (κ : ℝ) : Measurable (lastZeroDrift κ) := by
  have h := measurable_sSup_mem (measurable_plusDrift κ) (isClosed_singleton (x := (0 : ℝ)))
  exact h

theorem measurable_postLastZero (κ : ℝ) : Measurable (postLastZero κ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hev : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 := continuous_eval.measurable
  have hℓ : Measurable fun w => lastZeroDrift κ w + t := (measurable_lastZeroDrift κ).add measurable_const
  exact (hev.comp (measurable_id.prodMk hℓ)).add (measurable_const.mul (measurable_coe_nnreal_real.comp hℓ))

theorem measurable_lastExit (κ y : ℝ) : Measurable (lastExit κ y) :=
  measurable_sSup_mem (measurable_drPath κ) isClosed_Ici

theorem measurable_ghat (κ y ε : ℝ) : Measurable (ghat κ y ε) :=
  measurable_hitLeAfter (fun u => (ContinuousMap.measurable_eval u).comp (measurable_drPath κ)) _
    (measurable_coe_nnreal_ennreal.comp (measurable_lastExit κ y))

theorem measurable_postY (κ y ε : ℝ) : Measurable (postY κ y ε) :=
  (measurable_drPath κ).comp (measurable_realShift_toNNReal (measurable_ghat κ y ε))

/-! ### `X → −∞` -/

theorem tendsto_drPath_of_div {κ : ℝ} (hκ : 0 < κ) {f : C(ℝ≥0, ℝ)}
    (hf : Tendsto (fun t : ℝ => f t.toNNReal / t) atTop (𝓝 0)) : Tendsto (drPath κ f) atTop atBot := by
  have htop : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h1 : Tendsto (fun u : ℝ≥0 => f u / (u : ℝ)) atTop (𝓝 0) := by
    have := hf.comp htop
    refine this.congr fun u => ?_
    simp [Real.toNNReal_coe]
  have h2 : Tendsto (fun u : ℝ≥0 => (u : ℝ) * (f u / (u : ℝ) - κ)) atTop atBot :=
    Tendsto.atTop_mul_neg (C := 0 - κ) (by linarith) htop (h1.sub_const κ)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with u hu
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [drPath_apply]
  field_simp

/-- `W`-a.s. `X_u = w_u − κu → −∞` (blueprint L5B, Lemma L5B.6). -/
theorem ae_tendsto_drPath {κ : ℝ} (hκ : 0 < κ) : ∀ᵐ w ∂realWienerLaw, Tendsto (drPath κ w) atTop atBot := by
  filter_upwards [ae_tendsto_div_realWiener] with w hw
  exact tendsto_drPath_of_div hκ hw

/-! ### The last zero is the last exit of `−B̃ − κ·` from `[0, ∞)` (deterministic) -/

/-- `ε − f`. -/
def reflectE (ε : ℝ) (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun v => ε - f v, by fun_prop⟩

theorem measurable_reflectE (ε : ℝ) : Measurable (reflectE ε) :=
  ContinuousMap.measurable_iff_eval.2 fun v => measurable_const.sub (ContinuousMap.measurable_eval v)

section LastZeroDet

variable {κ ε : ℝ} {w : C(ℝ≥0, ℝ)} {k : ℕ}

theorem drPath_negPath (κ : ℝ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) : drPath κ (negPath w) u = -(w u + κ * u) := by
  simp only [drPath_apply, negPath_apply]; ring

/-- On the event of the `k`-th last downcrossing of `X = −B̃ − κ·` (level `0`), the last zero of `B̃ + κ·` is bounded and
equals the last exit. -/
theorem lastZeroDrift_eq (hε : 0 < ε)
    (hk : downT κ 0 ε k (negPath w) ≠ ⊤ ∧ upT κ 0 ε (k + 1) (negPath w) = ⊤) :
    BddAbove {t : ℝ≥0 | w t + κ * t = 0} ∧ lastZeroDrift κ w = lastExit κ 0 (negPath w) := by
  obtain ⟨-, -, hX0, hafter, -⟩ := lastExit_spec hε hk
  set ρ := lastExit κ 0 (negPath w)
  have hbdd : BddAbove {t : ℝ≥0 | w t + κ * t = 0} := ⟨ρ, fun t ht => by
    by_contra hlt
    have := hafter t (not_le.1 hlt)
    rw [drPath_negPath, show w t + κ * t = 0 from ht] at this
    simp at this⟩
  have hρ : ρ ∈ {t : ℝ≥0 | w t + κ * t = 0} := by
    have := hX0; rw [drPath_negPath] at this
    show w ρ + κ * ρ = 0; linarith
  refine ⟨hbdd, le_antisymm (csSup_le ⟨ρ, hρ⟩ fun t ht => ?_) (le_csSup hbdd hρ)⟩
  by_contra hlt
  have := hafter t (not_le.1 hlt)
  rw [drPath_negPath, show w t + κ * t = 0 from ht] at this
  simp at this

theorem postLastZero_apply_eq (hε : 0 < ε)
    (hk : downT κ 0 ε k (negPath w) ≠ ⊤ ∧ upT κ 0 ε (k + 1) (negPath w) = ⊤) (t : ℝ≥0) :
    postLastZero κ w t = -drPath κ (negPath w) (lastExit κ 0 (negPath w) + t) := by
  rw [drPath_negPath, neg_neg, ← (lastZeroDrift_eq hε hk).2]
  rfl

/-- (C1) for the last-zero construction. -/
theorem postLastZero_pos (hε : 0 < ε)
    (hk : downT κ 0 ε k (negPath w) ≠ ⊤ ∧ upT κ 0 ε (k + 1) (negPath w) = ⊤) :
    postLastZero κ w 0 = 0 ∧ ∀ t, 0 < t → 0 < postLastZero κ w t := by
  obtain ⟨-, -, hX0, hafter, -⟩ := lastExit_spec hε hk
  refine ⟨?_, fun t ht => ?_⟩
  · rw [postLastZero_apply_eq hε hk, add_zero, hX0, neg_zero]
  · rw [postLastZero_apply_eq hε hk]
    have := hafter _ (lt_add_of_pos_right _ ht)
    linarith

/-- `τ_ε(Z) = D_k − ρ` for the last-zero construction. -/
theorem hitTime_postLastZero (hε : 0 < ε)
    (hk : downT κ 0 ε k (negPath w) ≠ ⊤ ∧ upT κ 0 ε (k + 1) (negPath w) = ⊤) :
    hitTime ε (postLastZero κ w) =
      (((downT κ 0 ε k (negPath w)).toNNReal - lastExit κ 0 (negPath w) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨-, hρD, -, -, hgt⟩ := lastExit_spec hε hk
  set ρ := lastExit κ 0 (negPath w)
  set D := (downT κ 0 ε k (negPath w)).toNNReal
  have hXD := drPath_downT_eq hε hk.1
  have hval : postLastZero κ w (D - ρ) = ε := by
    rw [postLastZero_apply_eq hε hk, add_tsub_cancel_of_le hρD.le, hXD]; ring
  unfold hitTime
  refine le_antisymm (iInf₂_le (D - ρ) hval) (le_iInf₂ fun t ht => ?_)
  by_contra hlt
  have hlt' : t < D - ρ := by exact_mod_cast not_le.1 hlt
  have h1 : ρ + t < D := by
    have := add_lt_add_right hlt' ρ
    rwa [add_tsub_cancel_of_le hρD.le] at this
  have := hgt (ρ + t) le_self_add h1
  rw [postLastZero_apply_eq hε hk] at ht
  linarith

/-- `ϑ_{τ_ε} Z = ε − Ŷ` for the last-zero construction. -/
theorem shiftAtHit_postLastZero (hε : 0 < ε)
    (hk : downT κ 0 ε k (negPath w) ≠ ⊤ ∧ upT κ 0 ε (k + 1) (negPath w) = ⊤) :
    shiftAtHit ε (postLastZero κ w) = reflectE ε (postY κ 0 ε (negPath w)) := by
  obtain ⟨-, hρD, -, -, -⟩ := lastExit_spec hε hk
  have hτ := hitTime_postLastZero hε hk
  have hXD := drPath_downT_eq hε hk.1
  have hlt : hitTime ε (postLastZero κ w) < ⊤ := by rw [hτ]; exact ENNReal.coe_lt_top
  ext v
  simp only [shiftAtHit, hlt, ↓reduceIte]
  rw [hτ, ENNReal.toNNReal_coe, postY_eq hε hk]
  simp only [shiftNN, ContinuousMap.coe_mk, reflectE, drPath_apply, realShift_apply]
  rw [postLastZero_apply_eq hε hk, ← add_assoc, add_tsub_cancel_of_le hρD.le]
  have := hXD
  simp only [drPath_apply] at this
  simp only [drPath_apply, NNReal.coe_add]
  linarith

end LastZeroDet

end DMS
end LBMHigherDim
