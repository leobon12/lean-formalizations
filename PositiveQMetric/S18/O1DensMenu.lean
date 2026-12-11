import PositiveQMetric.S18.O1Pers4Reg
import PositiveQMetric.S18.O1Ann

/-!
# O1-Dens, part 1: the menu, its local finiteness, the radius floor, and density from good windows

The menu (unit coordinates) is O1-Ann's label grid at every level `u ≤ 0`: the cube with centre
`δ_u g` (`δ_u = 64^u/(8d)`, `g ∈ ℤ^d`) and radius `ρ_u = 2·64^u` (`o1densMenu`, indexed through a bijection
`ℕ ≃ ℕ × ℤ^d`, level `u = −k`). It is locally finite (`o1dens_locFin`): radii are bounded above by `2`, so a
radius floor leaves finitely many levels, each with finitely many grid points near a point.

A **good level** `u` for a point `x` (`o1densLev`) is a menu cube of radius `2·64^u` with bit `true` whose centre is
within `ρ/32` of `x`. A **good window** (`o1densWin m bit t n`) asks that every `x` with `|x| ≤ 64^t` has at least
`(n+1)/2` good levels among the `n + 1` levels `t − 2n + 1, …, t − n + 1`.

`o1dens_of_win`: if the windows `(t, 2t + n₀)` are good for every `t`, the bit-only relaxed density
`O1Pers3Dens m φ bit` holds, with the floor `φ x N r = 2·64^{t − 2n + 1}` at the first `t` that covers `x`, makes `N`
levels available and puts the window below the scale `r` (`o1densT`). Distinct levels give disjoint relaxed working
sets because each centre is `ρ/32`-close to `x` (`o1pers4_relaxed_disjoint`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The menu -/

section Menu

variable {d : ℕ}

/-- The menu index bijection `ℕ ≃ ℕ × ℤ^d`. -/
def o1densIdx (d : ℕ) : ℕ ≃ ℕ × (Fin d → ℤ) :=
  (@Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite (ℕ × (Fin d → ℤ)))).symm

/-- The menu cube of the index `(k, g)`: level `u = −k`, centre `δ_u g`, radius `2·64^u`. -/
def o1densCube (d : ℕ) (kg : ℕ × (Fin d → ℤ)) : RationalCube d :=
  (fun i => o1annDelta d (-(kg.1 : ℤ)) * (kg.2 i : ℚ), o1annRho (-(kg.1 : ℤ)))

/-- **The menu.** -/
def o1densMenu (d : ℕ) : ℕ → RationalCube d := fun i => o1densCube d (o1densIdx d i)

theorem o1dens_menu_symm (kg : ℕ × (Fin d → ℤ)) :
    o1densMenu d ((o1densIdx d).symm kg) = o1densCube d kg := by
  simp only [o1densMenu, Equiv.apply_symm_apply]

theorem o1dens_cube_rad (kg : ℕ × (Fin d → ℤ)) :
    (((o1densCube d kg).2.1 : ℚ) : ℝ) = 2 * (64 : ℝ) ^ (-(kg.1 : ℤ)) := o1ann_rho_cast _

theorem o1dens_cube_centre (kg : ℕ × (Fin d → ℤ)) (i : Fin d) :
    ratPt (o1densCube d kg).1 i = (64 : ℝ) ^ (-(kg.1 : ℤ)) / (8 * d) * (kg.2 i : ℝ) := by
  rw [o1ann_ratPt_apply]
  simp only [o1densCube]
  push_cast
  rw [o1ann_delta_cast]

/-- **The menu is locally finite.** -/
theorem o1dens_locFin (hd : 0 < d) : O1Pers3LocFin (o1densMenu d) := by
  intro x ρ R hρ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- the levels
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 / ρ) (by norm_num : (1 : ℝ) < 64)
  set B : ℤ := ⌈(R + cubicalRadius x) * (8 * d) * (64 : ℝ) ^ K⌉ with hB
  set S : Finset (ℕ × (Fin d → ℤ)) :=
    Finset.range K ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Icc (-B) B with hS
  refine (S.finite_toSet.preimage (o1densIdx d).injective.injOn).subset ?_
  rintro i ⟨hρi, hRi⟩
  set kg := o1densIdx d i with hkg
  have hmi : o1densMenu d i = o1densCube d kg := rfl
  rw [hmi, o1dens_cube_rad] at hρi
  rw [hmi] at hRi
  have hpk : 0 < (64 : ℝ) ^ (-(kg.1 : ℤ)) := zpow_pos (by norm_num) _
  -- the level is below `K`
  have hk : kg.1 < K := by
    by_contra hge
    push Not at hge
    have h1 : (64 : ℝ) ^ (-(kg.1 : ℤ)) * (64 : ℝ) ^ (kg.1 : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    have h2 : (64 : ℝ) ^ K ≤ (64 : ℝ) ^ (kg.1 : ℤ) := by
      rw [zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hge
    have h4 : 2 / ρ < (64 : ℝ) ^ (kg.1 : ℤ) := hK.trans_le h2
    have h5 : 2 < ρ * (64 : ℝ) ^ (kg.1 : ℤ) := by
      have := mul_lt_mul_of_pos_left h4 hρ
      rwa [mul_div_cancel₀ _ hρ.ne'] at this
    have h6 : ρ * (64 : ℝ) ^ (kg.1 : ℤ) ≤ 2 * (64 : ℝ) ^ (-(kg.1 : ℤ)) * (64 : ℝ) ^ (kg.1 : ℤ) :=
      mul_le_mul_of_nonneg_right hρi (zpow_pos (by norm_num) _).le
    rw [mul_assoc, h1, mul_one] at h6
    linarith
  -- the grid index is in the box
  have hpK : (64 : ℝ) ^ (kg.1 : ℤ) ≤ (64 : ℝ) ^ K := by
    rw [zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hk.le
  refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 hk,
    Fintype.mem_piFinset.2 fun l => ?_⟩)
  have hc := abs_apply_le_cubicalRadius (ratPt (o1densCube d kg).1 - x) l
  have hxl := abs_apply_le_cubicalRadius x l
  rw [PiLp.sub_apply, o1dens_cube_centre] at hc
  have h1 : (64 : ℝ) ^ (-(kg.1 : ℤ)) / (8 * d) * |(kg.2 l : ℝ)| ≤ R + cubicalRadius x := by
    have := abs_sub_abs_le_abs_sub ((64 : ℝ) ^ (-(kg.1 : ℤ)) / (8 * d) * (kg.2 l : ℝ)) (x l)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (64 : ℝ) ^ (-(kg.1 : ℤ)) / (8 * d))] at this
    linarith
  have h2 : |(kg.2 l : ℝ)| ≤ (R + cubicalRadius x) * (8 * d) * (64 : ℝ) ^ (kg.1 : ℤ) := by
    have e : (64 : ℝ) ^ (-(kg.1 : ℤ)) * (64 : ℝ) ^ (kg.1 : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    have hq : 0 < (64 : ℝ) ^ (kg.1 : ℤ) := zpow_pos (by norm_num) _
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * d * (64 : ℝ) ^ (kg.1 : ℤ))
    calc |(kg.2 l : ℝ)| = (64 : ℝ) ^ (-(kg.1 : ℤ)) / (8 * d) * |(kg.2 l : ℝ)| *
          (8 * d * (64 : ℝ) ^ (kg.1 : ℤ)) := by
          field_simp
          rw [mul_assoc, e, mul_one]
      _ ≤ _ := by linarith
  have hR0 : 0 ≤ R + cubicalRadius x := by
    have h0 : 0 ≤ cubicalRadius (ratPt (o1densCube d kg).1 - x) := norm_nonneg _
    have hcx : 0 ≤ cubicalRadius x := norm_nonneg _
    linarith
  have h3 : |(kg.2 l : ℝ)| ≤ B := by
    refine h2.trans (le_trans ?_ (Int.le_ceil _))
    exact mul_le_mul_of_nonneg_left hpK (by positivity)
  rw [Finset.mem_Icc]
  constructor
  · have := neg_abs_le (kg.2 l : ℝ)
    exact_mod_cast (show -(B : ℝ) ≤ (kg.2 l : ℝ) by linarith)
  · have := le_abs_self (kg.2 l : ℝ)
    exact_mod_cast (show (kg.2 l : ℝ) ≤ B by linarith)

end Menu

/-! ## §2. Good levels and good windows -/

section Win

variable {d : ℕ}

/-- **A good level** `u` for `x`: a menu cube of radius `2·64^u`, with bit `true`, centred within `ρ/32` of `x`. -/
def o1densLev (m : ℕ → RationalCube d) (bit : ℕ → Bool) (x : Space d) (u : ℤ) : Prop :=
  ∃ i, ((m i).2.1 : ℝ) = 2 * (64 : ℝ) ^ u ∧ bit i = true ∧
    cubicalRadius (x - ratPt (m i).1) ≤ ((m i).2.1 : ℝ) / 32

open Classical in
/-- **A good window** `(t, n)`: every `x` with `|x| ≤ 64^t` has at least `(n+1)/2` good levels among
`t − 2n + 1, …, t − n + 1`. -/
def o1densWin (m : ℕ → RationalCube d) (bit : ℕ → Bool) (t n : ℕ) : Prop :=
  ∀ x : Space d, cubicalRadius x ≤ (64 : ℝ) ^ (t : ℤ) →
    n + 1 ≤ 2 * ((Finset.Icc ((t : ℤ) - 2 * n + 1) ((t : ℤ) - n + 1)).filter
      (fun u => o1densLev m bit x u)).card

/-- Good windows are monotone in the bits. -/
theorem o1dens_win_mono (m : ℕ → RationalCube d) {bit bit' : ℕ → Bool}
    (hb : ∀ i, bit i = true → bit' i = true) {t n : ℕ} (h : o1densWin m bit t n) :
    o1densWin m bit' t n := by
  classical
  intro x hx
  refine (h x hx).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun u hu => ?_))
  rw [Finset.mem_filter] at hu ⊢
  obtain ⟨i, h1, h2, h3⟩ := hu.2
  exact ⟨hu.1, i, h1, hb i h2, h3⟩

/-! ## §3. The level selection and the floor -/

/-- The conditions on the window index `t` for the point `x`, the number `N` and the scale `r`. -/
def o1densP (n₀ : ℕ) (x : Space d) (N : ℕ) (r : ℝ) (t : ℕ) : Prop :=
  cubicalRadius x ≤ (64 : ℝ) ^ (t : ℤ) ∧ 2 * N ≤ 2 * t + n₀ + 1 ∧
    10 * (64 : ℝ) ^ (1 - (t : ℤ) - n₀) ≤ r

open Classical in
/-- The first admissible window index. -/
def o1densT (n₀ : ℕ) (x : Space d) (N : ℕ) (r : ℝ) : ℕ :=
  if h : ∃ t, o1densP n₀ x N r t then Nat.find h else 0

theorem o1dens_T_spec (n₀ : ℕ) (x : Space d) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    o1densP n₀ x N r (o1densT n₀ x N r) := by
  classical
  have hex : ∃ t, o1densP n₀ x N r t := by
    obtain ⟨t₁, ht₁⟩ := pow_unbounded_of_one_lt (cubicalRadius x) (by norm_num : (1 : ℝ) < 64)
    have h1 : ∀ᶠ t : ℕ in atTop, cubicalRadius x ≤ (64 : ℝ) ^ (t : ℤ) := by
      filter_upwards [eventually_ge_atTop t₁] with t ht
      rw [zpow_natCast]
      exact ht₁.le.trans (pow_le_pow_right₀ (by norm_num) ht)
    have h3 : ∀ᶠ t : ℕ in atTop, 10 * (64 : ℝ) ^ (1 - (t : ℤ) - n₀) ≤ r := by
      filter_upwards [o1ann_eventually_small (1 - (n₀ : ℤ)) (by positivity : (0 : ℝ) < r / 5)] with t ht
      have e : (1 - (n₀ : ℤ) - t) = 1 - (t : ℤ) - n₀ := by ring
      rw [e] at ht
      linarith
    obtain ⟨t, h1t, h2t, h3t⟩ := (h1.and ((eventually_ge_atTop N).and h3)).exists
    exact ⟨t, h1t, by omega, h3t⟩
  simp only [o1densT, hex, dite_true]
  exact Nat.find_spec hex

/-- **The radius floor**: `2·64^{t − 2n + 1}` at the selected `t`, `n = 2t + n₀`. -/
def o1densPhi (n₀ : ℕ) : Space d → ℕ → ℝ → ℝ :=
  fun x N r => 2 * (64 : ℝ) ^ ((o1densT n₀ x N r : ℤ) - 2 * (2 * (o1densT n₀ x N r : ℤ) + n₀) + 1)

theorem o1dens_phi_pos (n₀ : ℕ) : ∀ (x : Space d) (N : ℕ) (r : ℝ), 0 < r → 0 < o1densPhi n₀ x N r :=
  fun x N r _ => by
    show 0 < 2 * (64 : ℝ) ^ ((o1densT n₀ x N r : ℤ) - 2 * (2 * (o1densT n₀ x N r : ℤ) + n₀) + 1)
    positivity

end Win

/-! ## §4. Density from good windows -/

/-- **The bit-only relaxed density from good windows** (deterministic): if every window `(t, 2t + n₀)` is good,
`O1Pers3Dens m (o1densPhi n₀) bit` holds. -/
theorem o1dens_of_win {p : Parameters} (m : ℕ → RationalCube p.d) (bit : ℕ → Bool) (n₀ : ℕ)
    (hwin : ∀ t : ℕ, o1densWin m bit t (2 * t + n₀)) : O1Pers3Dens m (o1densPhi n₀) bit := by
  classical
  intro x N r hr
  set t := o1densT n₀ x N r with ht
  obtain ⟨hxt, hNt, hrt⟩ := o1dens_T_spec n₀ x N hr
  rw [← ht] at hxt hNt hrt
  set n : ℕ := 2 * t + n₀ with hn
  set GF := (Finset.Icc ((t : ℤ) - 2 * n + 1) ((t : ℤ) - n + 1)).filter (fun u => o1densLev m bit x u)
    with hGF
  have hc : n + 1 ≤ 2 * GF.card := hwin t x hxt
  have hN : N ≤ GF.card := by omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hN
  let e : Fin N ≃ T := (T.equivFin.trans (finCongr hTc)).symm
  set uu : Fin N → ℤ := fun i => (e i).1 with huu
  have huGF : ∀ i, uu i ∈ GF := fun i => hT (e i).2
  have hu_inj : Function.Injective uu := fun i k hik => e.injective (Subtype.ext hik)
  have huI : ∀ i, uu i ∈ Finset.Icc ((t : ℤ) - 2 * n + 1) ((t : ℤ) - n + 1) :=
    fun i => (Finset.mem_filter.1 (huGF i)).1
  have huL : ∀ i, o1densLev m bit x (uu i) := fun i => (Finset.mem_filter.1 (huGF i)).2
  choose ii hrad hbit hclose using huL
  have hp : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  -- every selected radius is at most `2·64^{1 − t − n₀}`
  have hρtop : ∀ i, ((m (ii i)).2.1 : ℝ) ≤ 2 * (64 : ℝ) ^ (1 - (t : ℤ) - n₀) := by
    intro i
    rw [hrad i]
    have := (Finset.mem_Icc.1 (huI i)).2
    refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) ?_) (by norm_num)
    rw [hn] at this
    push_cast at this
    linarith
  have hρpos : ∀ i, (0 : ℝ) < ((m (ii i)).2.1 : ℝ) := fun i => o1pers3_rad_pos m (ii i)
  refine ⟨ii, hbit, fun i => ?_, fun i => ?_, fun i k hik => ?_, fun i => ⟨?_, ?_⟩⟩
  · -- the relaxed hole
    rw [o1pers3_mem_In_iff]
    have := hclose i
    have := hρpos i
    linarith
  · -- the relaxed working set lies in the cube of radius `r`
    intro v hv
    have h1 := hv.2
    rw [o1clip_mem_obox_iff hr]
    have t1 := cubicalRadius_sub_le v (ratPt (m (ii i)).1) x
    rw [cubicalRadius_sub_comm (ratPt (m (ii i)).1) x] at t1
    have := hclose i
    have := hρtop i
    have := hρpos i
    linarith
  · -- distinct levels have disjoint relaxed working sets
    have hne : uu i ≠ uu k := fun h => hik (hu_inj h)
    have hstep : ∀ a b : Fin N, uu a < uu b →
        64 * ((m (ii a)).2.1 : ℝ) ≤ ((m (ii b)).2.1 : ℝ) := by
      intro a b hab
      rw [hrad a, hrad b]
      have : (64 : ℝ) ^ (uu a + 1) ≤ (64 : ℝ) ^ (uu b) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_add_one₀ (by norm_num)] at this
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (o1pers4_relaxed_disjoint m (hclose i) (hclose k) (hstep i k hlt)).1
    · exact (o1pers4_relaxed_disjoint m (hclose k) (hclose i) (hstep k i hlt)).1.symm
  · -- the floor
    show 2 * (64 : ℝ) ^ ((t : ℤ) - 2 * (2 * (t : ℤ) + n₀) + 1) ≤ ((m (ii i)).2.1 : ℝ)
    rw [hrad i]
    have := (Finset.mem_Icc.1 (huI i)).1
    refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) ?_) (by norm_num)
    rw [hn] at this
    push_cast at this
    linarith
  · -- the centre is within `r`
    rw [cubicalRadius_sub_comm]
    have := hclose i
    have := hρtop i
    have := hρpos i
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.o1dens_locFin
#print axioms PositiveQMetric.o1dens_T_spec
#print axioms PositiveQMetric.o1dens_of_win
