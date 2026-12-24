import AlmostSureLFPP.SkelJ3
import NonposCharge.Proofs.S14AxPath
import NonposCharge.Proofs.S10LocC

/-!
# Step J19c, first part: weights on one metric

`W ψ E g = e^{ψg}·E`. Regularity of the limit metric (`regular_of_curves`), the change of the length of a curve under a change of the weight (`len_change`), and the setting `Skel.Lim` of J19 along subsequences (`Lim.sub`) and with the weight `e^{ψ f_i}` put into the metrics (`Lim.shift`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Lcz
open Skel
variable {d : ℕ}

/-- A lsc separating length metric whose finite curves are Euclidean continuous is locally regular. -/
theorem regular_of_curves (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength) (hcurve : EucCont D.toExtMetric) : IsLocallyRegular D.toExtMetric where
  isLength := hlen
  lsc_below V _ := by
    refine ⟨1, one_pos, fun x y x₀ y₀ _ _ _ _ hx hy _ => ?_⟩
    have h1 : Tendsto (fun n => (x n, y n)) atTop (𝓝 (x₀, y₀)) := hx.prodMk_nhds hy
    exact (lowerSemicontinuousAt_iff_le_liminf.1 (D.lowerSemicontinuous (x₀, y₀))).trans (liminf_le_liminf_of_le h1)
  escape_pos V hV ϱ hϱ := by
    have hw : ∀ x y, D (x, y) = weyl D.toExtMetric (fun _ => (1 : ℝ)) (x, y) := fun x y => by
      rw [weyl_const _ hlen one_pos, ENNReal.ofReal_one, one_mul]; rfl
    let g : Space d × (Fin d → ℝ) → Space d × Space d := fun q => (q.1, q.1 + WithLp.toLp 2 q.2)
    have hg : Continuous g := continuous_fst.prodMk (continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    have hS : IsCompact (g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ)) := (hV.prod (isCompact_sphere _ _)).image hg
    refine (iInf_compact_pos D hS ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    · rintro _ ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ h
      have h1 : x = x + WithLp.toLp 2 u := h
      have h2 : WithLp.toLp 2 u = (0 : Space d) := by simpa using h1.symm
      have h3 : u = 0 := congrArg WithLp.ofLp h2
      rw [mem_sphere_zero_iff_norm, h3, norm_zero] at hu
      exact hϱ.ne hu
    · change _ ≤ D (x, y)
      rw [hw]
      refine le_weyl fun P a b hP hL ha hb => ?_
      simp only at ha hb
      have hc := hcurve P a b hP hL
      let r : ℝ → ℝ := fun t => ‖WithLp.ofLp (P t) - WithLp.ofLp x‖
      have hr : ContinuousOn r (Icc a b) := (((PiLp.continuous_ofLp 2 _).comp_continuousOn hc).sub continuousOn_const).norm
      have hra : r a = 0 := by simp only [r, ha, sub_self, norm_zero]
      have hrb : ϱ ≤ r b := by
        by_contra h
        refine hy fun i => ?_
        have h1 := norm_le_pi_norm (WithLp.ofLp (P b) - WithLp.ofLp x) i
        rw [hb] at h1
        exact h1.trans_lt (hb ▸ not_le.1 h)
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hP.1 hr ⟨hra.le.trans hϱ.le, hrb⟩
      have hmem : (x, P t) ∈ g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ) := by
        refine ⟨(x, WithLp.ofLp (P t) - WithLp.ofLp x), ⟨hx, mem_sphere_zero_iff_norm.2 hrt⟩, Prod.ext rfl ?_⟩
        change x + WithLp.toLp 2 (WithLp.ofLp (P t) - WithLp.ofLp x) = P t
        rw [WithLp.toLp_sub]; simp
      refine (iInf₂_le (x, P t) hmem).trans ?_
      rw [hw, ← ha]
      exact weyl_le_sub D.toExtMetric _ hP hL le_rfl ht.1 ht.2

/-! ### Weights -/

/-- `e^{ψg}·E` -/
def W (ψ : ℝ) (E : ExtMetric (Space d)) (g : C(Space d, ℝ)) : ExtMetric (Space d) := weylMet E (expW ψ g)

variable {ψ : ℝ} {E : ExtMetric (Space d)}

theorem W_reg (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) : IsLocallyRegular (W ψ E g) := weylMet_isLocallyRegular hE (continuous_expW ψ g) (expW_pos ψ g)

theorem W_W (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) : W ψ (W ψ E g) g' = W ψ E (g + g') := by
  rw [W, W, W, weylMet_weylMet hE (continuous_expW ψ g) (expW_pos ψ g) (continuous_expW ψ g') (expW_pos ψ g')]
  congr 1
  funext x
  simp only [expW, ContinuousMap.add_apply]
  rw [← Real.exp_add]; congr 1; ring

theorem W_change (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) : W ψ E g' = W ψ (W ψ E g) (g' - g) := by rw [W_W hE, add_sub_cancel]

theorem W_zero (hE : IsLocallyRegular E) : W ψ E 0 = E := by
  have h : expW (d := d) ψ 0 = fun _ => ((1 : PosReal) : ℝ) := funext fun x => by simp [expW]
  rw [W, h, Nor.weylMet_const hE, Nor.smulMet_one]

theorem W_curve (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) (P : ℝ → Space d) (a b : ℝ) :
    ((W ψ E g).IsCurve P a b ∧ (W ψ E g).len P a b ≠ ∞) ↔ (E.IsCurve P a b ∧ E.len P a b ≠ ∞) := weylMet_curve_iff hE (continuous_expW ψ g) (expW_pos ψ g) P a b

/-- the length of a curve under one more weight which is `≤ e^{ψη}` on its trace -/
theorem W_len_le (hψ : 0 < ψ) (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) {P : ℝ → Space d} {a b η : ℝ} (hP : E.IsCurve P a b) (hη : ∀ t ∈ Icc a b, g (P t) ≤ η) :
    (W ψ E g).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * E.len P a b := by
  rw [W, weylMet_len_eq hE (continuous_expW ψ g) (expW_pos ψ g) hP]
  exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun t ht => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hη t ht) hψ.le)

/-- **change of the weight**: `len_{g'} P ≤ e^{ψη} len_g P` if `g' ≤ g + η` on the trace; and `P` is a finite curve for both or for none. -/
theorem len_change (hψ : 0 < ψ) (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) {S : Set (Space d)} {P : ℝ → Space d} {a b η : ℝ} (hP : FinCurve (W ψ E g) S P a b) (hη : ∀ x ∈ S, g' x - g x ≤ η) :
    FinCurve (W ψ E g') S P a b ∧ (W ψ E g').len P a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * (W ψ E g).len P a b := by
  rw [W_change hE g g']
  have h1 := (W_curve (ψ := ψ) (W_reg hE g) (g' - g) P a b).2 ⟨hP.1, hP.2⟩
  exact ⟨⟨h1.1, h1.2, hP.3⟩, W_len_le hψ (W_reg hE g) _ hP.1 fun t ht => hη _ (hP.3 ht)⟩

theorem pathMet_W (ψ : ℝ) (φ g : C(Space d, ℝ)) : pathMet ψ (φ + g) = W ψ (pathMet ψ φ) g := pathMet_add ψ φ g

theorem W_apply (D : LSCMetric (Space d)) (hD : IsLocallyRegular D.toExtMetric) (g : C(Space d, ℝ)) (p : Space d × Space d) : W ψ D.toExtMetric g p = expWeight ψ g D p :=
  hD.weylMet_apply (continuous_expW ψ g) (expW_pos ψ g) p

/-! ### The setting of J19 -/

section
variable {C : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)}

theorem reg (h : Lim ψ C f D φ) : IsLocallyRegular D.toExtMetric := regular_of_curves D h.length h.cont

theorem sub (h : Lim ψ C f D φ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Lim ψ C f D (fun n => φ (s n)) :=
  ⟨h.1, h.2, h.3, h.4, h.5, let ⟨E, h1, h2⟩ := h.6; ⟨E, fun i => (h1 i).comp hs, h2⟩⟩

theorem lsc_ext {A B : LSCMetric (Space d)} (h : A.toExtMetric = B.toExtMetric) (p : Space d × Space d) : A p = B p := congrArg (fun X : ExtMetric (Space d) => X p) h

/-- **shift of the setting**: for `C = 1` the metrics `e^{ψ f_i}T_n` converge to `e^{ψ f_i}·D` in the same sense. -/
theorem shift (h : Lim ψ 1 f D φ) (i : ℕ) : ∃ D' : LSCMetric (Space d), D'.toExtMetric = W ψ D.toExtMetric (f i) ∧ Lim ψ 1 (fun j => f j - f i) D' (fun n => φ n + f i) := by
  have hD := reg h
  obtain ⟨E, hE1, hE2⟩ := h.lim
  have hE : ∀ j p, E j p = W ψ D.toExtMetric (f j) p := fun j p => by
    have := hE2 j p
    rw [inv_one, ENNReal.ofReal_one, one_mul] at this
    rw [W_apply D hD]; exact le_antisymm this.2 this.1
  have hl : LowerSemicontinuous fun p => W ψ D.toExtMetric (f i) p := by
    have h1 : (fun p => W ψ D.toExtMetric (f i) p) = fun p => E i p := funext fun p => (hE i p).symm
    rw [h1]; exact (E i).2
  let D' : LSCMetric (Space d) := ⟨fun p => W ψ D.toExtMetric (f i) p, (W ψ D.toExtMetric (f i)).isExtMetric, hl⟩
  have hD' : D'.toExtMetric = W ψ D.toExtMetric (f i) := ExtMetric.ext fun _ => rfl
  have hr : IsLocallyRegular D'.toExtMetric := hD' ▸ W_reg hD _
  refine ⟨D', hD', h.pos, le_rfl, fun g R η hη => ?_, hr.isLength, fun P a b hP _ => isCurve_continuousOn hr hP, E, fun j => ?_, fun j p => ?_⟩
  · obtain ⟨j, hj⟩ := h.dir (g + f i) R η hη
    refine ⟨j, fun x hx => ?_⟩
    have := hj x hx
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at this ⊢
    rwa [sub_sub, add_comm]
  · simpa only [add_assoc, add_sub_cancel] using hE1 j
  · rw [inv_one, ENNReal.ofReal_one, one_mul, ← W_apply D' hr, hD', ← W_change hD, ← hE]
    exact ⟨le_rfl, le_rfl⟩

end

end AlmostSureLFPP.Lcz
