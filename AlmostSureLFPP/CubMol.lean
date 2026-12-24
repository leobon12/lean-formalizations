import AlmostSureLFPP.CubCt
import AlmostSureLFPP.DirShift

/-!
# Step CUb, part 7: the cutoff of a continuous function

`cutF o ε F` is `F` or `F ∗ κ_ε`. It is linear, it depends on `F` near the point only, and for a function which is Lipschitz near the point it is Lipschitz with the same constant and close to `F`.
`Lp K L`: the functions with `|f x - f x'| ≤ L ‖x - x'‖` on `K`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (ofCont)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ}

/-- the support of the mollifier, if there is one, is in the ball of radius `ρ₀` -/
def OAdm (o : Option (Mollifier d)) (ρ₀ : ℝ) : Prop := ∀ κ, o = some κ → tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀

theorem coord_le (x : Space d) (i : Fin d) : |x i| ≤ ‖x‖ := by simpa using abs_coord_le x 0 i

theorem norm_le_cbox {x y : Space d} {r : ℝ} (hr : 0 ≤ r) (h : x ∈ cbox y r) : ‖x - y‖ ≤ √(d : ℝ) * r := norm_le_of_mem_cbox hr fun i => by simpa using h i

theorem shift_mem {ε : Scale} {ρ₀ : ℝ} {w x : Space d} (hw : ‖w‖ ≤ ρ₀) : x - ε.1 • w ∈ cbox x (ρ₀ * ε.1) := fun i => by
  have h1 := (coord_le w i).trans hw
  have h2 : 0 < ε.1 := ε.2
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos h2]
  nlinarith

theorem cutF_near {o : Option (Mollifier d)} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ho : OAdm o ρ₀) (ε : Scale) {F F' : C(Space d, ℝ)} {x : Space d} {η : ℝ} (h : ∀ w ∈ cbox x (ρ₀ * ε.1), |F w - F' w| ≤ η) : |cutF o ε F x - cutF o ε F' x| ≤ η := by
  have h2 : 0 < ε.1 := ε.2
  cases o with
  | none => exact h x fun i => by simp; positivity
  | some κ => exact Shj.abs_mollify_sub_le κ ε ε F F' x fun w hw => h _ (shift_mem (by simpa using ho κ rfl hw))

theorem cutF_sub (o : Option (Mollifier d)) (ε : Scale) (F G : C(Space d, ℝ)) : cutF o ε (F - G) = cutF o ε F - cutF o ε G := by
  cases o with
  | none => rfl
  | some κ => ext x; exact S11.mollify_ofCont_sub κ ε F G x

theorem cutF_shift (o : Option (Mollifier d)) (ε : Scale) (F : C(Space d, ℝ)) (x u : Space d) : cutF o ε (F.comp ⟨fun y => y + u, by fun_prop⟩) x = cutF o ε F (x + u) := by
  cases o with
  | none => rfl
  | some κ =>
    change mollify κ ε (ofCont _) x = mollify κ ε (ofCont F) (x + u)
    rw [Shj.mollify_ofCont_eq, Shj.mollify_ofCont_eq]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change κ.1 w * F (x - ε.1 • w + u) = κ.1 w * F (x + u - ε.1 • w)
    congr 2; abel

/-- Lipschitz functions on `K` -/
def Lp (K : Set (Space d)) (L : ℝ) : Set C(Space d, ℝ) := {f | ∀ x ∈ K, ∀ x' ∈ K, |f x - f x'| ≤ L * ‖x - x'‖}

theorem Lp.mono {K K' : Set (Space d)} {L L' : ℝ} (hK : K' ⊆ K) (hL : L ≤ L') {f : C(Space d, ℝ)} (h : f ∈ Lp K L) : f ∈ Lp K' L' := fun x hx x' hx' => (h x (hK hx) x' (hK hx')).trans (by gcongr)

theorem Lp.sub {K : Set (Space d)} {L L' : ℝ} {f g : C(Space d, ℝ)} (h : f ∈ Lp K L) (h' : g ∈ Lp K L') : f - g ∈ Lp K (L + L') := fun x hx x' hx' => by
  have h1 := h x hx x' hx'
  have h2 := h' x hx x' hx'
  have h3 := abs_sub (f x - f x') (g x - g x')
  simp only [ContinuousMap.sub_apply]
  rw [show f x - g x - (f x' - g x') = f x - f x' - (g x - g x') by ring]
  linarith

theorem Lp.add {K : Set (Space d)} {L L' : ℝ} {f g : C(Space d, ℝ)} (h : f ∈ Lp K L) (h' : g ∈ Lp K L') : f + g ∈ Lp K (L + L') := fun x hx x' hx' => by
  have h1 := h x hx x' hx'
  have h2 := h' x hx x' hx'
  have h3 := abs_add_le (f x - f x') (g x - g x')
  simp only [ContinuousMap.add_apply]
  rw [show f x + g x - (f x' + g x') = f x - f x' + (g x - g x') by ring]
  linarith

theorem cutF_lip {o : Option (Mollifier d)} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ho : OAdm o ρ₀) (ε : Scale) {F : C(Space d, ℝ)} {K : Set (Space d)} {L : ℝ} (hF : F ∈ Lp K L) {x x' : Space d} (hx : cbox x (ρ₀ * ε.1) ⊆ K) (hx' : cbox x' (ρ₀ * ε.1) ⊆ K) :
    |cutF o ε F x - cutF o ε F x'| ≤ L * ‖x - x'‖ := by
  have h1 := cutF_shift o ε F x' (x - x')
  rw [add_sub_cancel] at h1
  rw [← h1]
  refine cutF_near hρ ho ε fun w hw => ?_
  have h2 := hF (w + (x - x')) (hx fun i => by simpa [add_sub_right_comm] using hw i) w (hx' hw)
  rwa [add_sub_cancel_left] at h2

theorem cutF_close {o : Option (Mollifier d)} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ho : OAdm o ρ₀) (ε : Scale) {F : C(Space d, ℝ)} {K : Set (Space d)} {L : ℝ} (hL : 0 ≤ L) (hF : F ∈ Lp K L) {x : Space d} (hx : cbox x (ρ₀ * ε.1) ⊆ K) :
    |cutF o ε F x - F x| ≤ L * (ρ₀ * ε.1) := by
  have h2 : 0 < ε.1 := ε.2
  cases o with
  | none => simp only [cutF, sub_self, abs_zero]; positivity
  | some κ =>
    refine Dir.abs_mollify_sub_le' κ ε F x fun w hw => ?_
    have hw' : ‖w‖ ≤ ρ₀ := by simpa using ho κ rfl hw
    refine (hF _ (hx (shift_mem hw')) x (hx fun i => by simp; positivity)).trans ?_
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h2.le, mul_comm ε.1]
    gcongr

/-! ### Measurability -/

theorem meas_cutF {Ω : Type*} {m : MeasurableSpace Ω} {o : Option (Mollifier d)} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (ho : OAdm o ρ₀) (ε : Scale) {F : Ω → C(Space d, ℝ)} {x : Space d} (hF : ∀ w ∈ cbox x (ρ₀ * ε.1), Measurable[m] fun ω => F ω w) :
    Measurable[m] fun ω => cutF o ε (F ω) x := by
  refine measurable_of_Ioi fun c => ?_
  refine meas_of_open (m := m) (isCompact_cbox x (ρ₀ * ε.1)) (O := {f | c < cutF o ε f x}) (fun f hf => ?_) hF
  have hf' : c < cutF o ε f x := hf
  refine ⟨(cutF o ε f x - c) / 2, by linarith, fun g hg => ?_⟩
  have h1 := cutF_near hρ ho ε hg
  have h2 := (abs_le.1 h1).1
  change c < cutF o ε g x
  linarith

theorem meas_Lp {Ω : Type*} {m : MeasurableSpace Ω} {K : Set (Space d)} (hK : IsCompact K) (L : ℝ) {F : Ω → C(Space d, ℝ)} (hF : ∀ x ∈ K, ∀ x' ∈ K, Measurable[m] fun ω => F ω x - F ω x') : MeasurableSet[m] {ω | F ω ∈ Lp K L} := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have : {ω | F ω ∈ Lp ∅ L} = univ := eq_univ_of_forall fun ω x hx => absurd hx (notMem_empty x)
    rw [this]; exact MeasurableSet.univ
  have h1 := meas_of_open (m := m) hK (O := {f | f ∉ Lp K L}) (fun f hf => by
    have hf' : ¬ ∀ x ∈ K, ∀ x' ∈ K, |f x - f x'| ≤ L * ‖x - x'‖ := hf
    push Not at hf'
    obtain ⟨x, hx, x', hx', h⟩ := hf'
    refine ⟨(|f x - f x'| - L * ‖x - x'‖) / 4, by linarith, fun g hg hgL => ?_⟩
    have h2 := hgL x hx x' hx'
    have h3 := hg x hx
    have h4 := hg x' hx'
    have h5 := abs_sub_abs_le_abs_sub (f x - f x') (g x - g x')
    have h6 := abs_sub (g x' - f x') (g x - f x)
    rw [show g x' - f x' - (g x - f x) = f x - f x' - (g x - g x') by ring] at h6
    linarith) (f := fun ω => F ω - ContinuousMap.const _ (F ω x₀)) fun x hx => hF x hx x₀ hx₀
  refine (congrArg (MeasurableSet[m]) (Set.ext fun ω => ?_)).mp h1.compl
  simp only [mem_compl_iff, mem_ofPred_eq, not_not, Lp, ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_sub_sub_cancel_right]

end AlmostSureLFPP.Cub
