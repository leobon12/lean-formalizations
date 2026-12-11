import BouRabeeGwynne.PaperObjects
import Mathlib.MeasureTheory.Function.Floor

/-!
# The grid of Paper §7

Blueprint W4 §7, *The grid*. Fix `h > 0` and `ρ = √d h`. The map `gridRound h` (`ϖ`) rounds coordinatewise to `h ℤ^d`, ties upwards (the
blueprint breaks ties lexicographically; only the properties below are used), `gridCuts h` (`H`) is the closed set off which `ϖ` is locally
constant, and `gridPoints h S` is the finite set `h ℤ^d ∩ S` for bounded `S` (`𝔊 = h ℤ^d ∩ B_{12ρ}(U)`).

* `norm_sub_gridRound_le`: `‖x - ϖ x‖ ≤ ρ / 2`;
* `isClosed_gridCuts`, `eventually_gridRound_eq`, `measurable_gridRound`;
* `gridPoints_finite`, `gridRound_mem_gridPoints`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

/-- The grid point `h (z_i)_i`. -/
noncomputable def gridPoint (h : ℝ) (z : Fin d → ℤ) : Euc d := WithLp.toLp 2 fun i => h * z i

@[simp] lemma gridPoint_apply (h : ℝ) (z : Fin d → ℤ) (i : Fin d) : gridPoint h z i = h * z i := rfl

/-- The integer coordinates of the rounding of `x` to `h ℤ^d`. -/
noncomputable def gridIndex (h : ℝ) (x : Euc d) : Fin d → ℤ := fun i => ⌊x i / h + 1 / 2⌋

/-- The map `ϖ`: rounding to `h ℤ^d` coordinatewise. -/
noncomputable def gridRound (h : ℝ) (x : Euc d) : Euc d := gridPoint h (gridIndex h x)

/-- The radius `ρ = √d h`. -/
noncomputable def gridRadius (d : ℕ) (h : ℝ) : ℝ := Real.sqrt d * h

lemma gridRadius_pos (hd : 0 < d) {h : ℝ} (hh : 0 < h) : 0 < gridRadius d h :=
  mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hd)) hh

lemma abs_coord_sub_gridRound_le {h : ℝ} (hh : 0 < h) (x : Euc d) (i : Fin d) : |x i - gridRound h x i| ≤ h / 2 := by
  have hfl := Int.floor_le (x i / h + 1 / 2)
  have hlt := Int.lt_floor_add_one (x i / h + 1 / 2)
  change |x i - h * (⌊x i / h + 1 / 2⌋ : ℝ)| ≤ h / 2
  have hx : x i = h * (x i / h) := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-- `‖x - ϖ x‖ ≤ ρ / 2`. -/
theorem norm_sub_gridRound_le {h : ℝ} (hh : 0 < h) (x : Euc d) : ‖x - gridRound h x‖ ≤ gridRadius d h / 2 := by
  have hbound : ‖x - gridRound h x‖ ^ 2 ≤ (gridRadius d h / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(x - gridRound h x) i‖ ^ 2 ≤ (h / 2) ^ 2 := fun i => by
      have := abs_coord_sub_gridRound_le hh x i
      have h0 := abs_nonneg (x i - gridRound h x i)
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ h0 this 2
    calc ∑ i, ‖(x - gridRound h x) i‖ ^ 2 ≤ ∑ _i : Fin d, (h / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = d * (h / 2) ^ 2 := by simp
      _ = (gridRadius d h / 2) ^ 2 := by
        unfold gridRadius
        have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
        calc (d : ℝ) * (h / 2) ^ 2 = (Real.sqrt d) ^ 2 * (h / 2) ^ 2 := by rw [this]
          _ = _ := by ring
  by_cases hd : 0 < d
  · exact abs_le_of_sq_le_sq' hbound (by have := gridRadius_pos hd hh; linarith) |>.2 |> fun h' => by
      simpa using h'
  · have : d = 0 := by omega
    subst this
    simp [Subsingleton.elim (x - gridRound h x) 0, gridRadius]

/-- The set `H` of points with a coordinate in `h (ℤ + 1/2)`. -/
def gridCuts (h : ℝ) : Set (Euc d) := {x | ∃ i : Fin d, x i / h + 1 / 2 ∈ range ((↑) : ℤ → ℝ)}

lemma isClosed_gridCuts (h : ℝ) : IsClosed (gridCuts (d := d) h) := by
  have : gridCuts (d := d) h = ⋃ i : Fin d, (fun x : Euc d => x i / h + 1 / 2) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x; simp [gridCuts]
  rw [this]
  refine isClosed_iUnion_of_finite fun i => ?_
  refine IsClosed.preimage ?_ Int.isClosedEmbedding_coe_real.isClosed_range
  fun_prop

/-- Off `H`, `ϖ` is locally constant. -/
theorem eventually_gridRound_eq {h : ℝ} {x : Euc d} (hx : x ∉ gridCuts h) :
    ∀ᶠ y in 𝓝 x, gridRound h y = gridRound h x := by
  have hcoord : ∀ i : Fin d, ∀ᶠ y : Euc d in 𝓝 x, gridIndex h y i = gridIndex h x i := by
    intro i
    have hni : x i / h + 1 / 2 ∉ range ((↑) : ℤ → ℝ) := fun hm => hx ⟨i, hm⟩
    set r := x i / h + 1 / 2 with hr
    have hlo : ((⌊r⌋ : ℤ) : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) fun heq => hni ⟨_, heq⟩
    have hhi : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
    have hcont : Continuous fun y : Euc d => y i / h + 1 / 2 := by fun_prop
    have hmem : ∀ᶠ y : Euc d in 𝓝 x, y i / h + 1 / 2 ∈ Ioo ((⌊r⌋ : ℤ) : ℝ) ((⌊r⌋ : ℝ) + 1) :=
      hcont.continuousAt.eventually_mem (Ioo_mem_nhds hlo hhi)
    filter_upwards [hmem] with y hy
    change ⌊y i / h + 1 / 2⌋ = ⌊r⌋
    exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
  filter_upwards [eventually_all.mpr hcoord] with y hy
  unfold gridRound
  rw [funext hy]

lemma measurable_gridIndex (h : ℝ) : Measurable (gridIndex (d := d) h) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Int.measurable_floor.comp ?_
  have : Continuous fun y : Euc d => y i / h + 1 / 2 := by fun_prop
  exact this.measurable

lemma continuous_gridPoint (h : ℝ) : Continuous (gridPoint (d := d) h) :=
  continuous_of_discreteTopology

lemma measurable_gridPoint (h : ℝ) : Measurable (gridPoint (d := d) h) :=
  measurable_of_countable _

lemma measurable_gridRound (h : ℝ) : Measurable (gridRound (d := d) h) :=
  (measurable_gridPoint h).comp (measurable_gridIndex h)

/-- The grid points of `h ℤ^d` in a set `S`. -/
def gridPoints (h : ℝ) (S : Set (Euc d)) : Set (Euc d) := range (gridPoint h) ∩ S

lemma gridRound_mem_range (h : ℝ) (x : Euc d) : gridRound h x ∈ range (gridPoint (d := d) h) := ⟨_, rfl⟩

/-- The grid points in a bounded set are finitely many. -/
theorem gridPoints_finite {h : ℝ} (hh : 0 < h) {S : Set (Euc d)} (hS : Bornology.IsBounded S) :
    (gridPoints h S).Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  have hN : ∃ N : ℤ, R / h ≤ N := ⟨⌈R / h⌉, Int.le_ceil _⟩
  obtain ⟨N, hN⟩ := hN
  have hfin : (Set.pi univ fun _ : Fin d => Icc (-N) N).Finite := Set.Finite.pi fun _ => (Set.finite_Icc _ _)
  refine (hfin.image (gridPoint h)).subset ?_
  rintro _ ⟨⟨z, rfl⟩, hzS⟩
  refine ⟨z, fun i _ => ?_, rfl⟩
  have hnorm : ‖gridPoint h z‖ ≤ R := by simpa using hR hzS
  have hcoord : |h * z i| ≤ R := by
    have := (PiLp.norm_apply_le (gridPoint h z) i).trans hnorm
    simpa [Real.norm_eq_abs] using this
  rw [abs_mul, abs_of_pos hh] at hcoord
  have hz : |(z i : ℝ)| ≤ N := by
    have : |(z i : ℝ)| ≤ R / h := by
      rw [le_div_iff₀ hh]
      linarith
    exact this.trans hN
  have hz' := abs_le.mp hz
  exact ⟨by exact_mod_cast hz'.1, by exact_mod_cast hz'.2⟩

lemma gridRound_mem_gridPoints {h : ℝ} {S : Set (Euc d)} {x : Euc d} (hx : gridRound h x ∈ S) :
    gridRound h x ∈ gridPoints h S :=
  ⟨gridRound_mem_range h x, hx⟩

end ParameterizedWalk
