import AlmostSureLFPP.BorPlane
import AlmostSureLFPP.BorField
import AlmostSureLFPP.ShlMain
import AlmostSureLFPP.LimMain

/-!
# Step C11: almost sure properties of `D` for the field `kk` on the canonical space

`ae_geom`: length metric, Euclidean continuity of finite curves, infinite at infinity (barrier theorem of the planar library, `q > 0`), contact in infinitely many shells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open LQGMetric (DistC normGFFLaw)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

theorem isLQG_exp {ψ q : ℝ} (hψ : 0 < ψ) (hq : IsCh 2 ψ q) : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q := by
  rcases hq with ⟨h, -⟩ | ⟨-, _, h⟩
  · omega
  · exact h

theorem far_scale {D D' : LSCMetric (Space 2)} {k : ℝ} (hk : 0 < k) (h : ∀ p, D' p = ENNReal.ofReal k * D p) (hD : ∀ (x : Space 2) (c : ℝ), ∃ R : ℝ, ∀ v, v ∉ obox 0 R → ENNReal.ofReal c < D (x, v)) (x : Space 2) (c : ℝ) :
    ∃ R : ℝ, ∀ v, v ∉ obox 0 R → ENNReal.ofReal c < D' (x, v) := by
  obtain ⟨R, hR⟩ := hD x (c / k)
  refine ⟨R, fun v hv => ?_⟩
  have h1 := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top (hR v hv)
  rwa [← ENNReal.ofReal_mul hk.le, mul_div_cancel₀ _ hk.ne', ← h] at h1

theorem ae_geom {ψ q : ℝ} (hψ : 0 < ψ) (hq : IsCh 2 ψ q) {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) :
    ∀ᵐ g ∂normGFFLaw, (D (kk g)).toExtMetric.IsLength ∧ EucCont (D (kk g)).toExtMetric ∧ (∀ (x : Space 2) (c : ℝ), ∃ R : ℝ, ∀ v, v ∉ obox 0 R → ENNReal.ofReal c < D (kk g) (x, v)) ∧ SInf (D (kk g)).toExtMetric := by
  have : IsProbabilityMeasure normGFFLaw := isProb
  have hk := isNormalized_kk
  have hq0 : 0 < q := SupercriticalLQGUniqueness.B2.QPos.dg20ExponentPositive_proved ⟨ψ, hψ⟩ q (isLQG_exp hψ hq)
  have hS := Shl.main_two le_rfl ψ q D hD normGFFLaw kk hk
  have hl := ST.ae_isLength hD normGFFLaw kk hk
  have hc := Nzr.ae_continuous_val normGFFLaw kk hD hk
  have hw := Dir.ae_weyl hD hk
  cases hD with
  | higher _ hd => omega
  | @plane hψ' 𝓓 h𝓓 =>
    have hb := SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.ae_barrier (SupercriticalLQGUniqueness.B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric h𝓓) hq0 normGFFLaw id isNorm_id
    have hls := h𝓓.2.1 normGFFLaw id (Tgt.plusCont_of_plane isNorm_id.1)
    filter_upwards [hS, hl, hc, hw, hb, hls] with g h1 h2 h3 h4 h5 h8
    have h3' := eucCont_of h3
    refine ⟨h2, h3', ?_, h1⟩
    -- the metric of `g` itself
    have e1 : HigherDimLQGMetric.addFun (kk g) (ContinuousMap.const _ (sa g)) = back g := by
      change HigherDimLQGMetric.addConst (HigherDimLQGMetric.addConst (back g) (-sa g)) (sa g) = back g
      rw [addConst_addConst, neg_add_cancel, addConst_zero]
    have e2 : toPlane (back g) = g := by
      ext φ
      change g (ST.pullTest (pushTest φ)) = g φ
      rw [ST.pullTest_pushTest]
    have e3 : ∀ p, Lim.ofPl (𝓓 g) p = ENNReal.ofReal (Real.exp (ψ * sa g)) * ofPlane 𝓓 (kk g) p := fun p => by
      have h6 := h4 (ContinuousMap.const _ (sa g)) p
      rw [e1] at h6
      have h7 : ofPlane 𝓓 (back g) p = Lim.ofPl (𝓓 g) p := by
        change (𝓓 (toPlane (back g))).1 _ = (𝓓 g).1 _
        rw [e2]
      rw [← h7, h6]
      exact ST.expWeight_const ψ (sa g) h2 p
    have hE := Real.exp_pos (ψ * sa g)
    have e4 : ∀ p, ofPlane 𝓓 (kk g) p = ENNReal.ofReal (Real.exp (ψ * sa g))⁻¹ * Lim.ofPl (𝓓 g) p := fun p => by
      rw [e3, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hE).le, inv_mul_cancel₀ hE.ne', ENNReal.ofReal_one, one_mul]
    have e5 : (Lim.ofPl (𝓓 g)).toExtMetric.IsLength := ST.isLength_ofPlane (D := fun _ => 𝓓 g) (g := 0) h8
    have e6 : EucCont (Lim.ofPl (𝓓 g)).toExtMetric := fun P a b hP hL => by
      obtain ⟨k1, k2, -⟩ := curve_of_le (E := (Lim.ofPl (𝓓 g)).toExtMetric) (F := (ofPlane 𝓓 (kk g)).toExtMetric) (inv_pos.2 hE) (fun p => (e4 p).le) hP hL
      exact h3' P a b k1 k2
    exact far_scale (inv_pos.2 hE) e4 (far_of_barrier h5 e5 e6)

/-- the weighted metric as a Borel function of the field -/
def A0 (D : Distribution 2 → LSCMetric (Space 2)) (f : C(Space 2, ℝ)) (g : DistC) : LSC 2 := (D (HigherDimLQGMetric.addFun (kk g) f)).toEpigraph

theorem measurable_A0 {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) (f : C(Space 2, ℝ)) : @Measurable _ _ _ (borel _) (A0 D f) := by
  let _ : MeasurableSpace (LSC 2) := borel _
  have : BorelSpace (LSC 2) := ⟨rfl⟩
  exact LSCMetric.isEmbedding_toEpigraph.continuous.measurable.comp ((Lim.measurable_D hD).comp ((HigherDimLQGMetric.measurable_addFun_left f).comp measurable_kk))

theorem ae_A0 {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) (f : C(Space 2, ℝ)) : ∀ᵐ g ∂normGFFLaw, (∀ p, A0 D f g p = expWeight ψ f (D (kk g)) p) ∧ A0 D f g = ewLSC ψ f (D (kk g)) := by
  have : IsProbabilityMeasure normGFFLaw := isProb
  filter_upwards [Dir.ae_weyl hD isNormalized_kk] with g hg
  have h1 : ∀ p, A0 D f g p = expWeight ψ f (D (kk g)) p := fun p => hg f p
  have h2 : LowerSemicontinuous (expWeight ψ f (D (kk g))) := by
    have : expWeight ψ f (D (kk g)) = A0 D f g := funext fun p => (h1 p).symm
    rw [this]; exact (A0 D f g).2
  exact ⟨h1, Subtype.ext (funext fun p => by rw [show (A0 D f g).1 p = _ from h1 p]; exact (Lim.ewLSC_apply h2 p).symm)⟩

end AlmostSureLFPP.Bor
