import ThickPoints.OgSmooth
import ThickPoints.LiMain
import ThickPoints.StatementCheckBall
import PositiveQMetric.S01.StationarySplit

/-!
# L8c: the upper bound for the inserted distances, all real `β` at once

From the smooth kernel (`smooth_upper`) to every band kernel by L6, for the set `goodSet` of sequences of functions. It is given by the rational strengths, so it is measurable; the potentials in it are those of the final kernel.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Og

variable {d : ℕ}

/-- The sequences `f` such that for all rational `β` the distance in `V` for `f_n + β (C_n(·,x) + C_n(·,y))` is at most of order `-1 - ξ min{a,β}`. -/
def goodSet (K : Space d → ℝ) (ξ a : ℝ) (V : Set (Space d)) (x y : Space d) : Set (ℕ → C(Space d, ℝ)) :=
  {f | ∀ q : ℚ, RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + q * pot K n x y z)) V x y) (-1 - ξ * min a q)}

/-- It is enough to have the bound for `ε = 1/(m+1)`. -/
theorem atMost_iff {D : ℕ → ℝ≥0∞} {c : ℝ} :
    RT6.AtMost D c ↔ ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (Real.exp ((c + 1 / ((m : ℝ) + 1)) * bandTime n)) :=
  ⟨fun h m => h _ (by positivity), Lb.AtMost.of_nat⟩

variable {K : Space d → ℝ}

/-- The field `-(g + β·potentials)` as a continuous function. -/
def shift (hK : IsBandKernel K) (x y : Space d) (β : ℝ) (n : ℕ) (g : C(Space d, ℝ)) : C(Space d, ℝ) :=
  ⟨fun z => -(g z + β * pot K n x y z), (g.continuous.add (continuous_const.mul (continuous_pot hK n x y))).neg⟩

theorem measurable_shift (hK : IsBandKernel K) (x y : Space d) (β : ℝ) (n : ℕ) : Measurable (shift hK x y β n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  have h0 : Measurable fun g : C(Space d, ℝ) => g z := ContinuousMap.measurable_iff_eval.1 measurable_id z
  exact (h0.add_const (β * pot K n x y z)).neg

theorem measurable_inserted (hK : IsBandKernel K) (ξ : ℝ) {V : Set (Space d)} (hV : IsOpen V) (x y : Space d) (β : ℝ) (n : ℕ) :
    Measurable fun f : ℕ → C(Space d, ℝ) => weightedDistanceIn ξ (fun z => -(f n z + β * pot K n x y z)) V x y := by
  have h1 : Measurable fun g : C(Space d, ℝ) => weightedDistanceIn ξ (shift hK x y β n g) V x y := (S01.measurable_weightedDistanceIn_contField ξ hV x y).comp (measurable_shift hK x y β n)
  exact h1.comp (measurable_pi_apply n)

theorem measurableSet_goodSet (hK : IsBandKernel K) (ξ a : ℝ) {V : Set (Space d)} (hV : IsOpen V) (x y : Space d) : MeasurableSet (goodSet K ξ a V x y) := by
  have hm : ∀ (q : ℚ) (n : ℕ), Measurable fun f : ℕ → C(Space d, ℝ) => weightedDistanceIn ξ (fun z => -(f n z + q * pot K n x y z)) V x y :=
    fun q n => measurable_inserted hK ξ hV x y q n
  have h2 : goodSet K ξ a V x y = ⋂ (q : ℚ) (m : ℕ), {f | ∀ᶠ n : ℕ in atTop,
      weightedDistanceIn ξ (fun z => -(f n z + q * pot K n x y z)) V x y ≤ ENNReal.ofReal (Real.exp ((-1 - ξ * min a q + 1 / ((m : ℝ) + 1)) * bandTime n))} := by
    ext f; simp only [goodSet, mem_ofPred_eq, mem_iInter, atMost_iff]
  rw [h2]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun m => ?_
  simp only [eventually_atTop, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_le (hm q n) measurable_const

theorem goodSet_stable {ξ a : ℝ} (hξ : 0 < ξ) {V : Set (Space d)} (hV : Bornology.IsBounded V) (x y : Space d) :
    ∀ f ∈ goodSet K ξ a V x y, ∀ g : ℕ → C(Space d, ℝ), (∀ R δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z, ‖z‖ ≤ R → |f n z - g n z| ≤ δ * n) → g ∈ goodSet K ξ a V x y := by
  intro f hf g hfg q
  obtain ⟨R, hR⟩ := hV.exists_norm_le
  refine atMost_congr hξ (fun δ hδ => ?_) (hf q)
  filter_upwards [hfg R (δ / 2) (half_pos hδ)] with n hn z hz
  have h1 := (le_abs_self _).trans (hn z (hR z hz))
  have h2 := mul_le_mul_of_nonneg_left (natCast_le n) (half_pos hδ).le
  linarith

/-- **L8c for every band kernel** `K`, with the potentials of `K`. -/
theorem upper_kernel.{u} (h6 : RT6.StL6.{u}) (hd : 3 ≤ d) (hK : IsBandKernel K) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) {U : Set (Space d)} (hU : IsOpen U)
    (hc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
        ∀ᵐ ω ∂P, ∀ β : ℝ, RT6.AtMost (fun n => passageDist ξ (fun z => H n z ω + β * pot K n x y z) (pathsBetween {x} {y} V)) (-1 - ξ * min (-q) β) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ϱ, a, ha, ha', rfl⟩ := hq
  have hK₀ := isBandKernel_smoothKernel (d := d)
  obtain ⟨V, hVU, hVo, hVb, h⟩ := smooth_upper hd (smoothKernel d) hK₀ hξ hU hc hx hy hxy
  rw [show charge (smoothKernel d) ξ = AlmostSureLFPP.lfppCharge ξ ϱ a from (AlmostSureLFPP.Proofs.lfppCharge_eq_setCharge hd hξ ϱ ha ha' (smoothKernel d)).symm] at h
  refine ⟨V, hVU, hVo, hVb, fun P W H hW hH => ?_⟩
  have h7 := h6 (smoothKernel d).1 K (by omega) hK₀ hK (goodSet K ξ (-AlmostSureLFPP.lfppCharge ξ ϱ a) V x y) (measurableSet_goodSet hK _ _ hVo x y) (goodSet_stable hξ hVb x y)
    (fun P W H hW hH => by
      filter_upwards [h P W H hW hH] with ω hω
      exact ⟨fun n => ⟨fun z => H n z ω, (hH n).continuous ω⟩, fun q => atMost_kernel hK₀ hK hξ (hω q), fun _ _ => rfl⟩) P W H hW hH
  filter_upwards [h7] with ω hω β
  obtain ⟨f, hf, hfH⟩ := hω
  have h1 := atMost_real (f := fun n z => f n z) (g := fun n z => pot K n x y z) hξ (fun n z => pot_bounds hK n x y z) hf β
  simp only [hfH] at h1
  have h2 : ∀ n, passageDist ξ (fun z => H n z ω + β * pot K n x y z) (pathsBetween {x} {y} V) = weightedDistanceIn ξ (fun z => -(H n z ω + β * pot K n x y z)) V x y := fun n =>
    Li.passageDist_points (((hH n).continuous ω).add (continuous_const.mul (continuous_pot hK n x y))) ξ hVo x y
  simpa only [h2] using h1

/-- **L8c**, from L6. -/
theorem main_L8c_of.{u} (h6 : RT6.StL6.{u}) : RT6.StL8c.{u} := fun hd _ _ hξ hq _ hU hc _ hx _ hy hxy =>
  upper_kernel h6 hd ST.isBandKernel_ballKernel hξ hq hU hc hx hy hxy

end ThickPoints.Og

