import ConformalDimension.Graph.Net
import ConformalDimension.Graph.Weights

/-!
# The weights `π`, `μ`, `ν`, `ρ` of the graph and (8.5) (blueprint A §A8.2 Nodes A8.W, A8.W5; packet PA-34)

For a net system `N : NetSystem D α ζ η R₀` (β := 32α):

* `N.nuW j x = ν = 2 sup{σ(w', j) : w' ∈ A_j, ∃ z ∈ A_j, x ∼ z ∼ w'}`, `N.muW j x = μ = min(max(η, ν), 1 − η)`;
* the recursion **(8.4)** on point functions: `N.piNat 0 = 1`, `N.piNat (n+1) = N.piStep (N.piNat n) (n+1)` with
  `piStep prev j x = max(π₀(x), η sup_{y ∈ A_j, D(x,y) < 8r_j} π₀(y))`, `π₀(y) = prev(p(y)) μ(y, j)`;
* on vertices: `v.pi = β^{lev v}` for `lev v ≤ 0` and `N.piNat (lev v) (x_v)` otherwise; `v.mu`, `v.pi0 = π(p v) μ(v)`,
  `v.rho = π(v)/π(p v)`; `v.piStar = inf_{w ∼ v} π(w)`, `v.rhoStar = inf_{w ∼ v} ρ(w)`.

**(8.5)**: `π > 0` (`pi_pos`); `η π(p v) ≤ π(v) ≤ (1 − η) π(p v)` (`eta_mul_pi_par_le`, `pi_le_mul_pi_par`), i.e.
`η ≤ ρ ≤ 1 − η` (`eta_le_rho`, `rho_le`); `v ∼ w ⇒ η π(w) ≤ π(v)` (`pi_adj`); `ρ = β` at levels `≤ 0` (`rho_of_nonpos`);
**(W5′)** `ρ(v) ≤ c` whenever `μ(w) ≤ c` for all `w ∼ v` (`rho_le_of_forall_mu_le`, `lev v ≥ 1`); `μ(v) ≤ ρ(v)`
(`mu_le_rho`); **(W5″)** `η^{lev v − k} π(anc_k v) ≤ π(v) ≤ (1 − η)^{lev v − k} π(anc_k v)` (`pi_anc_bounds`), and
`π(v) ≤ (1 − η)^{lev v}` for `lev v ≥ 0` (`pi_le_pow`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d} {α ζ η R₀ : ℝ}

namespace NetSystem

variable (N : NetSystem D α ζ η R₀)

/-- `ν(x, j) = 2 sup{σ(w', j) : w' ∈ A_j, ∃ z ∈ A_j, D(x,z) < 8r_j, D(z,w') < 8r_j}` (A8.W). -/
def nuW (j : ℤ) (x : Rd d) : ℝ :=
  2 * sSup (sigmaW D α ζ R₀ j '' {w' | w' ∈ N.A j ∧ ∃ z ∈ N.A j, D.1 (x, z) < 8 * rScale α R₀ j ∧
    D.1 (z, w') < 8 * rScale α R₀ j})

/-- `μ(x, j) = min(max(η, ν(x, j)), 1 − η)` (A8.W). -/
def muW (j : ℤ) (x : Rd d) : ℝ := min (max η (N.nuW j x)) (1 - η)

/-- `π₀(x) = prev(p(x)) μ(x, j)` at level `j`, for the weights `prev` of level `j − 1`. -/
def piZero (prev : Rd d → ℝ) (j : ℤ) (x : Rd d) : ℝ := prev (N.parPt j x) * N.muW j x

/-- One step of **(8.4)**: `π(x) = max(π₀(x), η sup{π₀(y) : y ∈ A_j, D(x, y) < 8 r_j})`. -/
def piStep (prev : Rd d → ℝ) (j : ℤ) (x : Rd d) : ℝ :=
  max (N.piZero prev j x) (η * sSup (N.piZero prev j '' {y | y ∈ N.A j ∧ D.1 (x, y) < 8 * rScale α R₀ j}))

/-- The weights of the levels `n ∈ ℕ` as point functions (level `0`: `π = β^0 = 1`). -/
def piNat : ℕ → Rd d → ℝ
  | 0 => fun _ => 1
  | n + 1 => N.piStep (piNat n) ((n : ℤ) + 1)

@[simp] theorem piNat_zero (x : Rd d) : N.piNat 0 x = 1 := rfl

theorem piNat_succ (n : ℕ) (x : Rd d) : N.piNat (n + 1) x = N.piStep (N.piNat n) ((n : ℤ) + 1) x := rfl

/-! ### `ν` and `μ` -/

theorem two_sigmaW_le_nuW {j : ℤ} {x z w' : Rd d} (hz : z ∈ N.A j) (hw' : w' ∈ N.A j)
    (hxz : D.1 (x, z) < 8 * rScale α R₀ j) (hzw : D.1 (z, w') < 8 * rScale α R₀ j) :
    2 * sigmaW D α ζ R₀ j w' ≤ N.nuW j x :=
  mul_le_mul_of_nonneg_left (sigmaW_le_sSup ⟨hw', z, hz, hxz, hzw⟩) two_pos.le

theorem eta_le_muW (hη : η ≤ 1 - η) (j : ℤ) (x : Rd d) : η ≤ N.muW j x :=
  le_min (le_max_left _ _) hη

theorem muW_le (j : ℤ) (x : Rd d) : N.muW j x ≤ 1 - η := min_le_right _ _

theorem nuW_nonneg (j : ℤ) (x : Rd d) : 0 ≤ N.nuW j x :=
  mul_nonneg two_pos.le (sSup_sigmaW_nonneg _)

/-- `ν(x, j) ≤ 2 sup_S σ(·, j)` for any set `S` containing the points two neighbour steps from `x`. -/
theorem nuW_le_of_subset {j : ℤ} {x : Rd d} {S : Set (Rd d)}
    (hS : ∀ w' ∈ N.A j, ∀ z ∈ N.A j, D.1 (x, z) < 8 * rScale α R₀ j → D.1 (z, w') < 8 * rScale α R₀ j → w' ∈ S) :
    N.nuW j x ≤ 2 * sSup (sigmaW D α ζ R₀ j '' S) :=
  mul_le_mul_of_nonneg_left (sSup_sigmaW_mono fun w' ⟨hw', z, hz, h1, h2⟩ => hS w' hw' z hz h1 h2) two_pos.le

/-- `μ ≤ min(1, η + ν)` (used for (8.9)). -/
theorem muW_le_min (hη0 : 0 ≤ η) (j : ℤ) (x : Rd d) : N.muW j x ≤ min 1 (η + N.nuW j x) := by
  have hν := N.nuW_nonneg j x
  refine le_min ((min_le_right _ _).trans (by linarith)) ((min_le_left _ _).trans (max_le ?_ ?_))
  · linarith
  · linarith

/-- `μ` is monotone in `ν`: `ν ≥ m ⇒ μ ≥ min(max(η, m), 1 − η)`. -/
theorem le_muW {j : ℤ} {x : Rd d} {m : ℝ} (h : m ≤ N.nuW j x) : min (max η m) (1 - η) ≤ N.muW j x :=
  min_le_min_right _ (max_le_max_left _ h)

/-! ### The step `piStep` -/

variable {N}

theorem piZero_nonneg (hη : η ≤ 1 - η) (hη0 : 0 ≤ η) {prev : Rd d → ℝ} (hprev : ∀ y, 0 ≤ prev y) (j : ℤ)
    (x : Rd d) : 0 ≤ N.piZero prev j x :=
  mul_nonneg (hprev _) (hη0.trans (N.eta_le_muW hη j x))

theorem piZero_le {prev : Rd d → ℝ} (hprev : ∀ y, 0 ≤ prev y) (j : ℤ)
    (x : Rd d) : N.piZero prev j x ≤ (1 - η) * prev (N.parPt j x) := by
  rw [piZero, mul_comm]
  exact mul_le_mul_of_nonneg_right (N.muW_le j x) (hprev _)

theorem bddAbove_piZero (hη0 : 0 ≤ η) {prev : Rd d → ℝ}
    (hprev : ∀ y, 0 ≤ prev y ∧ prev y ≤ 1) (j : ℤ) (S : Set (Rd d)) : BddAbove (N.piZero prev j '' S) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  have h1 := piZero_le (N := N) (fun y => (hprev y).1) j y
  have h2 := (hprev (N.parPt j y)).2
  have h3 : (1 - η) * prev (N.parPt j y) ≤ 1 * 1 :=
    mul_le_mul (by linarith) h2 (hprev _).1 zero_le_one
  linarith

theorem piZero_le_piStep (prev : Rd d → ℝ) (j : ℤ) (x : Rd d) : N.piZero prev j x ≤ N.piStep prev j x :=
  le_max_left _ _

theorem eta_piZero_le_piStep (hη0 : 0 ≤ η) {prev : Rd d → ℝ}
    (hprev : ∀ y, 0 ≤ prev y ∧ prev y ≤ 1) {j : ℤ} {x y : Rd d} (hy : y ∈ N.A j)
    (hxy : D.1 (x, y) < 8 * rScale α R₀ j) : η * N.piZero prev j y ≤ N.piStep prev j x :=
  (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_piZero hη0 hprev j _)
    (Set.mem_image_of_mem (N.piZero prev j)
      (show y ∈ {y | y ∈ N.A j ∧ D.1 (x, y) < 8 * rScale α R₀ j} from ⟨hy, hxy⟩))) hη0).trans
    (le_max_right _ _)

theorem piStep_le (hη0 : 0 < η) {prev : Rd d → ℝ} {j : ℤ} {x : Rd d} {c : ℝ} (hc : 0 ≤ c)
    (h1 : N.piZero prev j x ≤ c)
    (h2 : ∀ y ∈ N.A j, D.1 (x, y) < 8 * rScale α R₀ j → η * N.piZero prev j y ≤ c) :
    N.piStep prev j x ≤ c := by
  refine max_le h1 ?_
  have hS : sSup (N.piZero prev j '' {y | y ∈ N.A j ∧ D.1 (x, y) < 8 * rScale α R₀ j}) ≤ c / η := by
    refine Real.sSup_le ?_ (div_nonneg hc hη0.le)
    rintro _ ⟨y, hy, rfl⟩
    rw [le_div_iff₀ hη0]
    linarith [h2 y hy.1 hy.2]
  calc η * sSup (N.piZero prev j '' {y | y ∈ N.A j ∧ D.1 (x, y) < 8 * rScale α R₀ j}) ≤ η * (c / η) :=
        mul_le_mul_of_nonneg_left hS hη0.le
    _ = c := by field_simp

/-- `0 < π ≤ 1` at the levels `n ≥ 0` (every point). -/
theorem piNat_pos_le (hη0 : 0 < η) (hη : η ≤ 1 - η) : ∀ (n : ℕ) (x : Rd d), 0 < N.piNat n x ∧ N.piNat n x ≤ 1
  | 0, x => by simp
  | n + 1, x => by
    have ih := piNat_pos_le hη0 hη n
    have hprev : ∀ y, 0 ≤ N.piNat n y ∧ N.piNat n y ≤ 1 := fun y => ⟨(ih y).1.le, (ih y).2⟩
    rw [piNat_succ]
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (mul_pos (ih _).1 (hη0.trans_le (N.eta_le_muW hη _ x))) (piZero_le_piStep _ _ _)
    · refine piStep_le hη0 zero_le_one ?_ ?_
      · have h1 := piZero_le (N := N) (fun y => (hprev y).1) ((n : ℤ) + 1) x
        have h2 := (ih (N.parPt ((n : ℤ) + 1) x)).2
        nlinarith
      · intro y _ _
        have h1 := piZero_le (N := N) (fun y => (hprev y).1) ((n : ℤ) + 1) y
        have h2 := (ih (N.parPt ((n : ℤ) + 1) y)).2
        have h3 := piZero_nonneg (N := N) hη hη0.le (fun y => (hprev y).1) ((n : ℤ) + 1) y
        nlinarith

/-- **(8.5)**, horizontal part, one step: if `prev` satisfies the horizontal bound at level `j − 1`, then so does
`piStep prev j` at level `j`. -/
theorem piStep_adj (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {prev : Rd d → ℝ}
    (hprev : ∀ y, 0 ≤ prev y ∧ prev y ≤ 1) {j : ℤ}
    (hadj : ∀ x' ∈ N.A (j - 1), ∀ y' ∈ N.A (j - 1), D.1 (x', y') < 8 * rScale α R₀ (j - 1) →
      η * prev y' ≤ prev x')
    {x y : Rd d} (hy : y ∈ N.A j) (hxy : D.1 (x, y) < 8 * rScale α R₀ j) :
    η * N.piStep prev j y ≤ N.piStep prev j x := by
  have hη0 := hP.eta_pos
  have hη : η ≤ 1 - η := by linarith [hP.eta_lt_half]
  set c := N.piStep prev j x / η with hc
  have hx0 : 0 ≤ N.piStep prev j x :=
    (piZero_nonneg hη hη0.le (fun y => (hprev y).1) j x).trans (piZero_le_piStep _ _ _)
  have hcpos : 0 ≤ c := div_nonneg hx0 hη0.le
  have key : N.piStep prev j y ≤ c := by
    refine piStep_le hη0 hcpos ?_ ?_
    · rw [hc, le_div_iff₀ hη0]
      have := eta_piZero_le_piStep hη0.le hprev hy hxy
      linarith
    · intro z hz hyz
      -- `η π₀(z) ≤ (1 − η) prev(p z) η ≤ (1 − η) prev(p x) ≤ π(x)/η`
      have hpx := N.parPt_mem j x
      have hpz := N.parPt_mem j z
      have hd : D.1 (N.parPt j x, N.parPt j z) < 8 * rScale α R₀ (j - 1) := by
        have e1 := N.metric_parPt_le j x
        have e2 := N.metric_parPt_le j z
        have t1 := D.apply_triangle (N.parPt j x) x (N.parPt j z)
        have t2 := D.apply_triangle x y (N.parPt j z)
        have t3 := D.apply_triangle y z (N.parPt j z)
        have h24 := hP.r24_add_lt hR₀ j
        have hr := hP.r_pos hR₀ j
        rw [D.apply_comm (N.parPt j x) x] at t1
        linarith
      have hh := hadj _ hpx _ hpz hd
      have hz1 := piZero_le (N := N) (fun y => (hprev y).1) j z
      have hz0 := (hprev (N.parPt j z)).1
      have hxp : η * prev (N.parPt j x) ≤ N.piStep prev j x := by
        have := piZero_le_piStep (N := N) prev j x
        have hm := N.eta_le_muW hη j x
        have hpx0 := (hprev (N.parPt j x)).1
        rw [piZero] at this
        nlinarith
      rw [hc, le_div_iff₀ hη0]
      have h1η : 0 ≤ 1 - η := by linarith
      calc η * N.piZero prev j z * η = η ^ 2 * N.piZero prev j z := by ring
        _ ≤ η ^ 2 * ((1 - η) * prev (N.parPt j z)) := mul_le_mul_of_nonneg_left hz1 (sq_nonneg η)
        _ = (1 - η) * η * (η * prev (N.parPt j z)) := by ring
        _ ≤ (1 - η) * η * prev (N.parPt j x) := mul_le_mul_of_nonneg_left hh (mul_nonneg h1η hη0.le)
        _ = (1 - η) * (η * prev (N.parPt j x)) := by ring
        _ ≤ (1 - η) * N.piStep prev j x := mul_le_mul_of_nonneg_left hxp h1η
        _ ≤ N.piStep prev j x := by nlinarith
  calc η * N.piStep prev j y ≤ η * c := mul_le_mul_of_nonneg_left key hη0.le
    _ = N.piStep prev j x := by rw [hc]; field_simp

/-- **(8.5)**, vertical upper bound, one step: `piStep prev j x ≤ (1 − η) prev(p(x))`. -/
theorem piStep_le_mul (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) {prev : Rd d → ℝ}
    (hprev : ∀ y, 0 ≤ prev y ∧ prev y ≤ 1) {j : ℤ}
    (hadj : ∀ x' ∈ N.A (j - 1), ∀ y' ∈ N.A (j - 1), D.1 (x', y') < 8 * rScale α R₀ (j - 1) →
      η * prev y' ≤ prev x')
    (x : Rd d) : N.piStep prev j x ≤ (1 - η) * prev (N.parPt j x) := by
  have hη0 := hP.eta_pos
  have hη : η ≤ 1 - η := by linarith [hP.eta_lt_half]
  have h1η : 0 ≤ 1 - η := by linarith
  refine piStep_le hη0 (mul_nonneg h1η (hprev _).1) (piZero_le (fun y => (hprev y).1) j x) ?_
  intro z hz hxz
  have hd : D.1 (N.parPt j x, N.parPt j z) < 8 * rScale α R₀ (j - 1) := by
    have e1 := N.metric_parPt_le j x
    have e2 := N.metric_parPt_le j z
    have t1 := D.apply_triangle (N.parPt j x) x (N.parPt j z)
    have t2 := D.apply_triangle x z (N.parPt j z)
    have h24 := hP.r24_add_lt hR₀ j
    have hr := hP.r_pos hR₀ j
    rw [D.apply_comm (N.parPt j x) x] at t1
    linarith
  have hh := hadj _ (N.parPt_mem j x) _ (N.parPt_mem j z) hd
  have hz1 := piZero_le (N := N) (fun y => (hprev y).1) j z
  have hz0 := (hprev (N.parPt j z)).1
  nlinarith

/-- **(8.5)**, horizontal part at the levels `n ≥ 0` (point form). -/
theorem piNat_adj (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) :
    ∀ (n : ℕ), ∀ x ∈ N.A n, ∀ y ∈ N.A n, D.1 (x, y) < 8 * rScale α R₀ n → η * N.piNat n y ≤ N.piNat n x
  | 0, x, _, y, _, _ => by simp; linarith [hP.eta_lt_one]
  | n + 1, x, _, y, hy, hxy => by
    have hη : η ≤ 1 - η := by linarith [hP.eta_lt_half]
    have hprev : ∀ y, 0 ≤ N.piNat n y ∧ N.piNat n y ≤ 1 := fun y =>
      ⟨(piNat_pos_le hP.eta_pos hη n y).1.le, (piNat_pos_le hP.eta_pos hη n y).2⟩
    rw [piNat_succ, piNat_succ]
    have hj : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
    refine piStep_adj hP hR₀ hprev ?_ (by exact_mod_cast hy) (by exact_mod_cast hxy)
    rw [hj]
    exact piNat_adj hP hR₀ n

end NetSystem

/-! ### Weights on vertices -/

namespace Vtx

variable {N : NetSystem D α ζ η R₀}

/-- **(8.4)** `π(v) = β^{lev v}` (`β = 32α`) for `lev v ≤ 0`, and the recursion `N.piNat` for `lev v ≥ 1`. -/
def pi (v : Vtx N) : ℝ := if v.lev ≤ 0 then (32 * α) ^ v.lev else N.piNat v.lev.toNat v.pt

/-- `μ(v) = μ(x_v, lev v)`. -/
def mu (v : Vtx N) : ℝ := N.muW v.lev v.pt

/-- `π₀(v) = π(p(v)) μ(v)`. -/
def pi0 (v : Vtx N) : ℝ := v.par.pi * v.mu

/-- `ρ(v) = π(v)/π(p(v))`. -/
def rho (v : Vtx N) : ℝ := v.pi / v.par.pi

/-- `π_*(v) = inf_{w ∼ v} π(w)` (blueprint A §A8.3). -/
def piStar (v : Vtx N) : ℝ := sInf (Vtx.pi '' {w | v.Adj w})

/-- `ρ_*(v) = inf_{w ∼ v} ρ(w)`. -/
def rhoStar (v : Vtx N) : ℝ := sInf (Vtx.rho '' {w | v.Adj w})

theorem pi_of_nonpos {v : Vtx N} (h : v.lev ≤ 0) : v.pi = (32 * α) ^ v.lev := ite_eq_left h

theorem pi_eq_piNat {v : Vtx N} {n : ℕ} (h : v.lev = n) : v.pi = N.piNat n v.pt := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pi_of_nonpos (by simp [h]), h]
    simp
  · rw [pi, ite_eq_right (by omega), h, Int.toNat_natCast]

theorem exists_nat_of_pos {v : Vtx N} (h : 0 < v.lev) : ∃ n : ℕ, v.lev = (n : ℤ) + 1 :=
  ⟨(v.lev - 1).toNat, by omega⟩

/-- `π(p v)` at a vertex of level `n + 1` is the level-`n` point weight of the parent point. -/
theorem pi_par_eq {v : Vtx N} {n : ℕ} (h : v.lev = (n : ℤ) + 1) :
    v.par.pi = N.piNat n (N.parPt v.lev v.pt) :=
  pi_eq_piNat (by simp [h])

theorem pi0_eq {v : Vtx N} {n : ℕ} (h : v.lev = (n : ℤ) + 1) :
    v.pi0 = N.piZero (N.piNat n) ((n : ℤ) + 1) v.pt := by
  rw [pi0, pi_par_eq h, mu, NetSystem.piZero, h]

theorem pi_eq_piStep {v : Vtx N} {n : ℕ} (h : v.lev = (n : ℤ) + 1) :
    v.pi = N.piStep (N.piNat n) ((n : ℤ) + 1) v.pt := by
  rw [pi_eq_piNat (n := n + 1) (by rw [h]; push_cast; ring), NetSystem.piNat_succ]

theorem mu_le (v : Vtx N) : v.mu ≤ 1 - η := N.muW_le _ _

variable (hP : ParamsA α ζ η)
include hP

theorem hη_le : η ≤ 1 - η := by linarith [hP.eta_lt_half]

theorem pi_pos (v : Vtx N) : 0 < v.pi := by
  by_cases h : v.lev ≤ 0
  · rw [pi_of_nonpos h]
    exact zpow_pos (by linarith [hP.alpha_pos]) _
  · rw [pi, ite_eq_right h]
    exact (N.piNat_pos_le hP.eta_pos (hη_le hP) _ _).1

theorem pi_le_one_of_nonneg {v : Vtx N} (h : 0 ≤ v.lev) : v.pi ≤ 1 := by
  rw [pi_eq_piNat (n := v.lev.toNat) (by omega)]
  exact (N.piNat_pos_le hP.eta_pos (hη_le hP) _ _).2


omit hP in
/-- **(8.4)** at levels `≥ 1`: `π₀(v) ≤ π(v)`. -/
theorem pi0_le_pi {v : Vtx N} (h : 0 < v.lev) : v.pi0 ≤ v.pi := by
  obtain ⟨n, hn⟩ := exists_nat_of_pos h
  rw [pi0_eq hn, pi_eq_piStep hn]
  exact NetSystem.piZero_le_piStep _ _ _

/-- **(8.4)** at levels `≥ 1`: `η π₀(w) ≤ π(v)` for `w ∼ v`. -/
theorem eta_pi0_le_pi {v w : Vtx N} (h : 0 < v.lev) (hw : v.Adj w) : η * w.pi0 ≤ v.pi := by
  obtain ⟨n, hn⟩ := exists_nat_of_pos h
  have hwn : w.lev = (n : ℤ) + 1 := hw.lev_eq ▸ hn
  rw [pi0_eq hwn, pi_eq_piStep hn]
  have hprev : ∀ y, 0 ≤ N.piNat n y ∧ N.piNat n y ≤ 1 := fun y =>
    ⟨(N.piNat_pos_le hP.eta_pos (hη_le hP) n y).1.le, (N.piNat_pos_le hP.eta_pos (hη_le hP) n y).2⟩
  have hmem : w.pt ∈ N.A ((n : ℤ) + 1) := hwn ▸ w.mem
  have hd : D.1 (v.pt, w.pt) < 8 * rScale α R₀ ((n : ℤ) + 1) := hn ▸ hw.2
  exact NetSystem.eta_piZero_le_piStep hP.eta_pos.le hprev hmem hd

/-- **(8.4)** at levels `≥ 1`: `π(v) ≤ c` whenever `π₀(v) ≤ c` and `η π₀(w) ≤ c` for all `w ∼ v`. -/
theorem pi_le_of {v : Vtx N} (h : 0 < v.lev) {c : ℝ} (hc : 0 ≤ c) (h1 : v.pi0 ≤ c)
    (h2 : ∀ w : Vtx N, v.Adj w → η * w.pi0 ≤ c) : v.pi ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_of_pos h
  rw [pi_eq_piStep hn]
  rw [pi0_eq hn] at h1
  refine NetSystem.piStep_le hP.eta_pos hc h1 ?_
  intro y hy hxy
  let w : Vtx N := ⟨v.lev, y, hn ▸ hy⟩
  have hw : v.Adj w := ⟨rfl, by simpa [w, hn] using hxy⟩
  have := h2 w hw
  rwa [pi0_eq (show w.lev = (n : ℤ) + 1 from hn)] at this

/-- **(8.5)** horizontal: `v ∼ w ⇒ η π(w) ≤ π(v)`. -/
theorem pi_adj (hR₀ : 0 < R₀) {v w : Vtx N} (h : v.Adj w) : η * w.pi ≤ v.pi := by
  by_cases hl : v.lev ≤ 0
  · have hwl : w.lev ≤ 0 := h.lev_eq ▸ hl
    rw [pi_of_nonpos hl, pi_of_nonpos hwl, ← h.lev_eq]
    have := zpow_pos (show (0 : ℝ) < 32 * α by linarith [hP.alpha_pos]) v.lev
    nlinarith [hP.eta_lt_one]
  · have hv : v.lev = (v.lev.toNat : ℤ) := by omega
    have hw : w.lev = (v.lev.toNat : ℤ) := by rw [← h.lev_eq]; exact hv
    rw [pi_eq_piNat hv, pi_eq_piNat hw]
    exact N.piNat_adj hP hR₀ _ v.pt (hv ▸ v.mem) w.pt (hw ▸ w.mem) (by rw [← hv]; exact h.2)

theorem mu_ge (v : Vtx N) : η ≤ v.mu := N.eta_le_muW (hη_le hP) _ _

/-- `π(v) = β π(p v)` at levels `≤ 0`. -/
theorem pi_eq_of_nonpos {v : Vtx N} (h : v.lev ≤ 0) : v.pi = 32 * α * v.par.pi := by
  have hβ : (32 * α : ℝ) ≠ 0 := by linarith [hP.alpha_pos]
  rw [pi_of_nonpos h, pi_of_nonpos (by simp; omega), lev_par, zpow_sub_one₀ hβ]
  rw [mul_comm ((32 * α) ^ v.lev), ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]

/-- **(8.5)** `ρ = β` at levels `≤ 0`. -/
theorem rho_of_nonpos {v : Vtx N} (h : v.lev ≤ 0) : v.rho = 32 * α := by
  rw [rho, pi_eq_of_nonpos hP h, mul_div_assoc, div_self (pi_pos hP _).ne', mul_one]

/-- **(8.5)** lower: `η π(p v) ≤ π(v)`. -/
theorem eta_mul_pi_par_le (v : Vtx N) : η * v.par.pi ≤ v.pi := by
  have hpp := pi_pos hP v.par
  by_cases h : v.lev ≤ 0
  · rw [pi_eq_of_nonpos hP h]
    nlinarith [hP.eta_lt]
  · have h1 := pi0_le_pi (v := v) (by omega)
    rw [pi0] at h1
    nlinarith [mu_ge hP v]

/-- **(8.5)** upper: `π(v) ≤ (1 − η) π(p v)`. -/
theorem pi_le_mul_pi_par (hR₀ : 0 < R₀) (v : Vtx N) : v.pi ≤ (1 - η) * v.par.pi := by
  have hpp := pi_pos hP v.par
  by_cases h : v.lev ≤ 0
  · rw [pi_eq_of_nonpos hP h]
    have : 32 * α ≤ 1 - η := by linarith [hP.beta_lt_half, hP.eta_lt_half]
    nlinarith
  · have hlev : 0 < v.lev := by omega
    have h1η : 0 ≤ 1 - η := by linarith [hη_le hP, hP.eta_pos]
    refine pi_le_of hP hlev (mul_nonneg h1η hpp.le) ?_ ?_
    · rw [pi0, mul_comm (1 - η)]
      exact mul_le_mul_of_nonneg_left (mu_le v) hpp.le
    · intro w hw
      have hpar := pi_adj hP hR₀ (hw.par hP hR₀)
      have hwp := pi_pos hP w.par
      have hm := mu_le w
      have hm0 := mu_ge hP w
      rw [pi0]
      have hη0 := hP.eta_pos
      nlinarith

theorem eta_le_rho (v : Vtx N) : η ≤ v.rho := by
  rw [rho, le_div_iff₀ (pi_pos hP _)]
  exact eta_mul_pi_par_le hP v

theorem rho_le (hR₀ : 0 < R₀) (v : Vtx N) : v.rho ≤ 1 - η := by
  rw [rho, div_le_iff₀ (pi_pos hP _)]
  exact pi_le_mul_pi_par hP hR₀ v

theorem rho_pos (v : Vtx N) : 0 < v.rho := div_pos (pi_pos hP v) (pi_pos hP v.par)

theorem pi_eq_rho_mul (v : Vtx N) : v.pi = v.rho * v.par.pi := by
  rw [rho, div_mul_cancel₀ _ (pi_pos hP v.par).ne']

/-- `μ(v) ≤ ρ(v)` at levels `≥ 1` (as `π(v) ≥ π₀(v)`). -/
theorem mu_le_rho {v : Vtx N} (h : 0 < v.lev) : v.mu ≤ v.rho := by
  rw [rho, le_div_iff₀ (pi_pos hP _), mul_comm]
  exact pi0_le_pi h

/-- **(W5′)** `ρ(v) ≤ c` whenever `μ(w) ≤ c` for every `w ∼ v` (levels `≥ 1`). -/
theorem rho_le_of_forall_mu_le (hR₀ : 0 < R₀) {v : Vtx N} (h : 0 < v.lev) {c : ℝ}
    (hc : ∀ w : Vtx N, v.Adj w → w.mu ≤ c) : v.rho ≤ c := by
  have hpp := pi_pos hP v.par
  have hcv := hc v (adj_refl hP.alpha_pos hR₀ v)
  have hc0 : 0 ≤ c := (hP.eta_pos.le.trans (mu_ge hP v)).trans hcv
  rw [rho, div_le_iff₀ hpp]
  refine pi_le_of hP h (mul_nonneg hc0 hpp.le) ?_ ?_
  · rw [pi0, mul_comm c]
    exact mul_le_mul_of_nonneg_left hcv hpp.le
  · intro w hw
    have hpar := pi_adj hP hR₀ (hw.par hP hR₀)
    have hwp := pi_pos hP w.par
    have hm := hc w hw
    have hm0 := mu_ge hP w
    have hη0 := hP.eta_pos
    rw [pi0]
    nlinarith

/-- **(W5″)**, iterate form: `η^n π(p^n v) ≤ π(v) ≤ (1 − η)^n π(p^n v)`. -/
theorem pi_iterate_bounds (hR₀ : 0 < R₀) (n : ℕ) (v : Vtx N) :
    η ^ n * (Vtx.par^[n] v).pi ≤ v.pi ∧ v.pi ≤ (1 - η) ^ n * (Vtx.par^[n] v).pi := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih v.par
    have hl := eta_mul_pi_par_le hP v
    have hu := pi_le_mul_pi_par hP hR₀ v
    have hη0 := hP.eta_pos
    have h1η : 0 ≤ 1 - η := by linarith [hη_le hP]
    constructor
    · calc η ^ (n + 1) * (Vtx.par^[n] v.par).pi = η * (η ^ n * (Vtx.par^[n] v.par).pi) := by ring
        _ ≤ η * v.par.pi := mul_le_mul_of_nonneg_left h1 hη0.le
        _ ≤ v.pi := hl
    · calc v.pi ≤ (1 - η) * v.par.pi := hu
        _ ≤ (1 - η) * ((1 - η) ^ n * (Vtx.par^[n] v.par).pi) := mul_le_mul_of_nonneg_left h2 h1η
        _ = (1 - η) ^ (n + 1) * (Vtx.par^[n] v.par).pi := by ring

/-- `π(v) = π(pⁿ v) Π_{t<n} ρ(pᵗ v)` (product form of (W5″), used for (8.9)). -/
theorem pi_iterate_eq_prod (n : ℕ) (v : Vtx N) :
    v.pi = (Vtx.par^[n] v).pi * ∏ t ∈ Finset.range n, (Vtx.par^[t] v).rho := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.prod_range_succ, pi_eq_rho_mul hP (Vtx.par^[n] v), ← Function.iterate_succ_apply' Vtx.par]
    ring

/-- `π(v) = π(anc_k v) Π_{t < lev v − k} ρ(pᵗ v)`. -/
theorem pi_eq_anc_mul_prod (k : ℤ) (v : Vtx N) :
    v.pi = (v.anc k).pi * ∏ t ∈ Finset.range (v.lev - k).toNat, (Vtx.par^[t] v).rho :=
  pi_iterate_eq_prod hP _ v

/-- **(W5″)** `η^{lev v − k} π(anc_k v) ≤ π(v) ≤ (1 − η)^{lev v − k} π(anc_k v)`. -/
theorem pi_anc_bounds (hR₀ : 0 < R₀) (k : ℤ) (v : Vtx N) :
    η ^ (v.lev - k).toNat * (v.anc k).pi ≤ v.pi ∧ v.pi ≤ (1 - η) ^ (v.lev - k).toNat * (v.anc k).pi :=
  pi_iterate_bounds hP hR₀ _ v

/-- `π(v) ≤ (1 − η)^{lev v}` for `lev v ≥ 0`. -/
theorem pi_le_pow (hR₀ : 0 < R₀) {v : Vtx N} (h : 0 ≤ v.lev) : v.pi ≤ (1 - η) ^ v.lev.toNat := by
  have h2 := (pi_anc_bounds hP hR₀ 0 v).2
  have h0 : (v.anc 0).pi = 1 := by
    rw [pi_eq_piNat (n := 0) (by rw [lev_anc h]; rfl)]
    rfl
  rw [h0, mul_one, sub_zero] at h2
  exact h2

/-! ### `π_*` and `ρ_*` -/

theorem piStar_le {v w : Vtx N} (hw : v.Adj w) : v.piStar ≤ w.pi :=
  csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; exact (pi_pos hP u).le⟩ ⟨w, hw, rfl⟩

theorem le_piStar (hR₀ : 0 < R₀) {v : Vtx N} {c : ℝ} (h : ∀ w : Vtx N, v.Adj w → c ≤ w.pi) : c ≤ v.piStar :=
  le_csInf ⟨v.pi, v, adj_refl hP.alpha_pos hR₀ v, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

theorem piStar_nonneg (hR₀ : 0 < R₀) (v : Vtx N) : 0 ≤ v.piStar :=
  le_piStar hP hR₀ fun w _ => (pi_pos hP w).le

theorem piStar_le_pi (hR₀ : 0 < R₀) (v : Vtx N) : v.piStar ≤ v.pi := piStar_le hP (adj_refl hP.alpha_pos hR₀ v)

theorem eta_pi_le_piStar (hR₀ : 0 < R₀) (v : Vtx N) : η * v.pi ≤ v.piStar :=
  le_piStar hP hR₀ fun _ hw => pi_adj hP hR₀ hw.symm

theorem rhoStar_le {v w : Vtx N} (hw : v.Adj w) : v.rhoStar ≤ w.rho :=
  csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; exact (rho_pos hP u).le⟩ ⟨w, hw, rfl⟩

theorem le_rhoStar (hR₀ : 0 < R₀) {v : Vtx N} {c : ℝ} (h : ∀ w : Vtx N, v.Adj w → c ≤ w.rho) : c ≤ v.rhoStar :=
  le_csInf ⟨v.rho, v, adj_refl hP.alpha_pos hR₀ v, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

theorem rhoStar_nonneg (hR₀ : 0 < R₀) (v : Vtx N) : 0 ≤ v.rhoStar :=
  le_rhoStar hP hR₀ fun w _ => (rho_pos hP w).le

end Vtx

end ConformalDimension.Graph
