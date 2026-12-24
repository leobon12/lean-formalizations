import AlmostSureLFPP.SlfMain
import PositiveQMetric.S11.NoiseKeepingFine
import PositiveQMetric.S12.LocalArrayLocality

/-!
# Step B1 (noise model), part 3: the cutoff of a deterministic function

`Skel.cutF o ε f` is `f` (no mollifier) or `f ∗ κ_ε`. It is linear, commutes with constants and with the zoom, depends only on `f` near the point, and is close to `f` where `f` varies slowly.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (ofCont affineComp affinePt)
open PositiveQMetric.S11 (mollify_ofCont_sub mollify_ofCont_apply)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Evn
open Skel
variable {d : ℕ}

/-- the mollifier, if there is one, is supported in the ball of radius `ρ₀` -/
def Sp (o : Option (Mollifier d)) (ρ₀ : ℝ) : Prop := ∀ κ, o = some κ → tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀

theorem sp_of [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : W.Adm o ρ₀) : Sp o ρ₀ := by
  rintro κ rfl
  cases W <;> exact h

theorem cutF_sub (o : Option (Mollifier d)) (ε : Scale) (f g : C(Space d, ℝ)) : cutF o ε (f - g) = cutF o ε f - cutF o ε g := by
  cases o with
  | none => rfl
  | some κ => exact ContinuousMap.ext fun x => mollify_ofCont_sub κ ε f g x

theorem cutF_add_const (o : Option (Mollifier d)) (ε : Scale) (f : C(Space d, ℝ)) (c : ℝ) : cutF o ε (f + ContinuousMap.const _ c) = cutF o ε f + ContinuousMap.const _ c := by
  cases o with
  | none => rfl
  | some κ =>
    refine ContinuousMap.ext fun x => ?_
    change mollify κ ε (ofCont _) x = mollify κ ε (ofCont f) x + c
    rw [← mollify_addConst, Slf.addConst_ofCont]

theorem measurable_cutF (o : Option (Mollifier d)) (ε : Scale) : Measurable (cutF (d := d) o ε) := by
  cases o with
  | none => exact measurable_id
  | some κ => exact (measurable_mollifiedField κ ε).comp HigherDimLQGMetric.measurable_ofCont

/-- `(f ∘ zoom)` cut at `ε` is `f` cut at `rε`, zoomed -/
theorem cutF_zoom (o : Option (Mollifier d)) (r ε : Scale) (z : Space d) (f : C(Space d, ℝ)) (x : Space d) :
    cutF o ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ f (z + r.1 • x) = cutF o ε (f.comp (affinePt r.1 z)) x := by
  cases o with
  | none => change f _ = f (r.1 • x + z); rw [add_comm]
  | some κ =>
    have h := Slf.mollifiedField_zoom κ r ε z (g := ofCont f) (g' := ofCont (f.comp (affinePt r.1 z))) (c := 0) (by
      rw [HigherDimLQGMetric.affineComp_ofCont r.2, HigherDimLQGMetric.addConst_zero]) x
    rwa [add_zero] at h

section
variable {o : Option (Mollifier d)} {ρ₀ : ℝ}

theorem sp_test {κ : Mollifier d} (hκ : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) (ε : Scale) (x y : Space d) (h : mollifierTest κ ε x y ≠ 0) : ‖y - x‖ ≤ max ρ₀ 0 * ε.1 := by
  have h1 := mollifierTest_tsupport_subset_closedBall κ ε x (R := max ρ₀ 0) (fun z hz => (mem_closedBall_zero_iff.1 (hκ hz)).trans (le_max_left _ _)) (subset_tsupport _ h)
  rw [mem_closedBall_iff_norm, mul_comm] at h1
  exact h1

/-- the cutoff at `x` depends only on the function near `x` -/
theorem cutF_local (ho : Sp o ρ₀) (ε : Scale) {f g : C(Space d, ℝ)} {x : Space d} (h : ∀ y, ‖y - x‖ ≤ max ρ₀ 0 * ε.1 → f y = g y) : cutF o ε f x = cutF o ε g x := by
  cases o with
  | none => exact h x (by rw [sub_self, norm_zero]; exact mul_nonneg (le_max_right _ _) ε.2.le)
  | some κ =>
    change mollify κ ε (ofCont f) x = mollify κ ε (ofCont g) x
    rw [mollify_ofCont_apply, mollify_ofCont_apply]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : mollifierTest κ ε x y = 0
    · simp only [hy, zero_mul]
    · simp only [h y (sp_test (ho κ rfl) ε x y hy)]

/-- the cutoff at `x` is close to the value if the function varies little near `x` -/
theorem cutF_close (ho : Sp o ρ₀) (ε : Scale) {f : C(Space d, ℝ)} {x : Space d} {δ : ℝ} (h : ∀ y, ‖y - x‖ ≤ max ρ₀ 0 * ε.1 → |f y - f x| ≤ δ) : |cutF o ε f x - f x| ≤ δ := by
  have h0 := h x (by rw [sub_self, norm_zero]; exact mul_nonneg (le_max_right _ _) ε.2.le)
  cases o with
  | none => exact h0
  | some κ =>
    change |mollify κ ε (ofCont f) x - f x| ≤ δ
    have hk := mollifierTest κ ε x
    have hi : ∀ F : C(Space d, ℝ), Integrable fun y => mollifierTest κ ε x y * F y := fun F =>
      ((mollifierTest κ ε x).contDiff.continuous.mul F.continuous).integrable_of_hasCompactSupport (mollifierTest κ ε x).hasCompactSupport.mul_right
    have hc : ∀ c : ℝ, ∫ y, mollifierTest κ ε x y * c = c := fun c => by rw [integral_mul_const, integral_mollifierTest, one_mul]
    have key : ∀ y, mollifierTest κ ε x y * (f x - δ) ≤ mollifierTest κ ε x y * f y ∧ mollifierTest κ ε x y * f y ≤ mollifierTest κ ε x y * (f x + δ) := fun y => by
      by_cases hy : mollifierTest κ ε x y = 0
      · simp only [hy, zero_mul, le_refl, and_self]
      · have h1 := abs_le.1 (h y (sp_test (ho κ rfl) ε x y hy))
        have h2 := mollifierTest_nonneg κ ε x y
        exact ⟨mul_le_mul_of_nonneg_left (by linarith) h2, mul_le_mul_of_nonneg_left (by linarith) h2⟩
    rw [mollify_ofCont_apply, abs_le]
    have h1 := integral_mono (hi (ContinuousMap.const _ (f x - δ))) (hi f) fun y => (key y).1
    have h2 := integral_mono (hi f) (hi (ContinuousMap.const _ (f x + δ))) fun y => (key y).2
    simp only [ContinuousMap.const_apply, hc] at h1 h2
    constructor <;> linarith

end

end AlmostSureLFPP.Evn
