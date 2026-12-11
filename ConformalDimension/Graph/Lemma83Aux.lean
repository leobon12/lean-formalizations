import ConformalDimension.Graph.GraphMetric
import ConformalDimension.Graph.NetCrossing

/-!
# Lemma 8.3, lower bound: the auxiliary lengths `λ` and the crossing estimate
(blueprint A §A8.3 (L1)–(L3), LB1; packet PA-34)

For a net system `N` (vertices `Vtx N`), with `π_*(v) = inf_{w ∼ v} π(w)`:

* `v.lam w = λ(v, w)`: `0` if `v = w`; `min(π_*(v), π_*(w))` on a level; `π_*(c)/η⁴` between a vertex `c` and the
  vertex one level below (on links: `c` and its parent); symmetric (`lam_comm`);
* **(L1)** `η⁴ λ ≤ ℓ` on every link (`eta4_lam_le_ell`);
* **(L2)** every non-trivial link at `v` has `λ ≥ η² π(v)` (`eta2_pi_le_lam`, `eta2_pi_le_lam'`);
* **(L3)** `λ(a, b) ≤ π(b)` for `a ∼ b`, and `π(p w) ≤ λ(w, p w)` (`lam_adj_le_pi`, `pi_par_le_lam`);
* **LB1** (`crossing_cost`): a horizontal level-`(n+1)` walk that starts within `D`-distance `r_n` of a level-`n` vertex
  `z`, keeps its balls `B_{4r_{n+1}}` inside `B_{2r_n}(x_z)` and ends with a ball leaving `B_{2r_n}(x_z)` has
  `λ`-cost `≥ π_*(z)` (via (8.6), `one_le_sum_rhoStar`, after removing the stays).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d} {α ζ η R₀ : ℝ} {N : NetSystem D α ζ η R₀}

theorem ParamsA.rScale_succ (hP : ParamsA α ζ η) (R₀ : ℝ) (j : ℤ) :
    rScale α R₀ (j + 1) = α * rScale α R₀ j := by
  rw [hP.r_eq R₀ (j + 1), add_sub_cancel_right]

/-- A point at `D`-distance `≤ R` from `y` has a `4r`-ball meeting `B_R(y)` (a geodesic point; `r, R > 0`). -/
theorem ball_inter_nonempty_of_le (hL : D.IsLength) [ProperSpace D.Space] {x y : Rd d} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (h : D.1 (x, y) ≤ R) :
    ({p | D.1 (x, p) < 4 * r} ∩ {p | D.1 (y, p) < R}).Nonempty := by
  by_cases hxy : D.1 (x, y) < 2 * r
  · refine ⟨y, ?_, ?_⟩
    · show D.1 (x, y) < 4 * r
      linarith
    · show D.1 (y, y) < R
      rw [D.apply_self]
      exact hR
  · push Not at hxy
    obtain ⟨P, hP0, hP1, hPd, -, -⟩ := exists_geodesicMap D hL x y
    have hL0 : 0 ≤ D.1 (x, y) := D.nonneg _ _
    refine ⟨P (2 * r), ?_, ?_⟩
    · show D.1 (x, P (2 * r)) < 4 * r
      have := hPd 0 ⟨le_rfl, hL0⟩ (2 * r) ⟨by linarith, hxy⟩
      rw [hP0, sub_zero, abs_of_pos (by linarith)] at this
      rw [this]
      linarith
    · show D.1 (y, P (2 * r)) < R
      have := hPd (D.1 (x, y)) ⟨hL0, le_rfl⟩ (2 * r) ⟨by linarith, hxy⟩
      rw [hP1, abs_of_nonpos (by linarith)] at this
      rw [this]
      linarith

namespace Vtx

open Classical in
/-- The auxiliary lengths `λ` (blueprint A §A8.3): `λ(v, v) = 0`; `λ(v, w) = min(π_*(v), π_*(w))` on a level;
`λ(c, c') = π_*(c)/η⁴` when `lev c = lev c' + 1` (on links: `c'` is the parent of `c`); symmetric. -/
def lam (v w : Vtx N) : ℝ :=
  if v = w then 0
  else if v.lev = w.lev then min v.piStar w.piStar
  else if v.lev = w.lev + 1 then v.piStar / η ^ 4
  else if w.lev = v.lev + 1 then w.piStar / η ^ 4
  else 0

theorem lam_self (v : Vtx N) : v.lam v = 0 := by simp [lam]

theorem lam_comm (v w : Vtx N) : v.lam w = w.lam v := by
  unfold lam
  split_ifs <;> first | rfl | exact min_comm _ _ | (exfalso; omega) | simp_all

theorem lam_of_adj {v w : Vtx N} (h : v.Adj w) (hne : v ≠ w) : v.lam w = min v.piStar w.piStar := by
  simp [lam, hne, h.lev_eq]

theorem lam_par (v : Vtx N) : v.lam v.par = v.piStar / η ^ 4 := by
  have h1 : v ≠ v.par := (par_ne v).symm
  have h2 : ¬v.lev = v.par.lev := by simp only [lev_par]; omega
  have h3 : v.lev = v.par.lev + 1 := by simp only [lev_par]; omega
  unfold lam
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

variable (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
include hP hR₀

theorem lam_nonneg (v w : Vtx N) : 0 ≤ v.lam w := by
  have h4 : 0 < η ^ 4 := pow_pos hP.eta_pos 4
  unfold lam
  split_ifs
  · exact le_rfl
  · exact le_min (piStar_nonneg hP hR₀ v) (piStar_nonneg hP hR₀ w)
  · exact div_nonneg (piStar_nonneg hP hR₀ v) h4.le
  · exact div_nonneg (piStar_nonneg hP hR₀ w) h4.le
  · exact le_rfl

theorem lam_adj_le_piStar {v w : Vtx N} (h : v.Adj w) : v.lam w ≤ v.piStar := by
  by_cases hne : v = w
  · rw [hne, lam_self]
    exact piStar_nonneg hP hR₀ w
  · rw [lam_of_adj h hne]
    exact min_le_left _ _

/-- **(L3)**, first half: `λ(a, b) ≤ π(b)` for `a ∼ b`. -/
theorem lam_adj_le_pi {a b : Vtx N} (h : a.Adj b) : a.lam b ≤ b.pi := by
  rw [lam_comm]
  exact (lam_adj_le_piStar hP hR₀ h.symm).trans (piStar_le_pi hP hR₀ b)

omit hR₀ in
theorem eta_le_one : η ≤ 1 := hP.eta_lt_one.le

/-- **(L3)**, second half: `π(p w) ≤ λ(w, p w)`. -/
theorem pi_par_le_lam (w : Vtx N) : w.par.pi ≤ w.lam w.par := by
  have hη0 := hP.eta_pos
  have h4 : 0 < η ^ 4 := pow_pos hη0 4
  rw [lam_par, le_div_iff₀ h4]
  have h1 := eta_pi_le_piStar hP hR₀ w
  have h2 := eta_mul_pi_par_le hP w
  have hp := (pi_pos hP w.par).le
  have hη2 : η ^ 4 ≤ η ^ 2 := pow_le_pow_of_le_one hη0.le (eta_le_one hP) (by norm_num)
  calc w.par.pi * η ^ 4 ≤ w.par.pi * η ^ 2 := mul_le_mul_of_nonneg_left hη2 hp
    _ = η * (η * w.par.pi) := by ring
    _ ≤ η * w.pi := mul_le_mul_of_nonneg_left h2 hη0.le
    _ ≤ w.piStar := h1

/-- **(L1)** `η⁴ λ ≤ ℓ` on every link. -/
theorem eta4_lam_le_ell {v w : Vtx N} (h : v.Link w) : η ^ 4 * v.lam w ≤ v.ell w := by
  have hη0 := hP.eta_pos
  have h4 : 0 < η ^ 4 := pow_pos hη0 4
  have h41 : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le (eta_le_one hP)
  by_cases hne : v = w
  · rw [hne, lam_self, ell_self, mul_zero]
  rw [ell_of_ne hne]
  have hv := (pi_pos hP v).le
  have hw := (pi_pos hP w).le
  rcases h with h | rfl | rfl
  · rw [lam_of_adj h hne]
    have hm : 0 ≤ min v.piStar w.piStar := le_min (piStar_nonneg hP hR₀ v) (piStar_nonneg hP hR₀ w)
    calc η ^ 4 * min v.piStar w.piStar ≤ 1 * min v.piStar w.piStar := mul_le_mul_of_nonneg_right h41 hm
      _ ≤ v.piStar := by rw [one_mul]; exact min_le_left _ _
      _ ≤ v.pi := piStar_le_pi hP hR₀ v
      _ ≤ v.pi + w.pi := by linarith
  · rw [lam_par, mul_div_cancel₀ _ h4.ne']
    have := piStar_le_pi hP hR₀ v
    linarith
  · rw [lam_comm, lam_par, mul_div_cancel₀ _ h4.ne']
    have := piStar_le_pi hP hR₀ w
    linarith

/-- **(L2)** A non-trivial link at `v` has `λ ≥ η² π(v)`. -/
theorem eta2_pi_le_lam {v w : Vtx N} (h : v.Link w) (hne : v ≠ w) : η ^ 2 * v.pi ≤ v.lam w := by
  have hη0 := hP.eta_pos
  have hη1 := eta_le_one hP
  have h4 : 0 < η ^ 4 := pow_pos hη0 4
  have hv := (pi_pos hP v).le
  rcases h with h | rfl | rfl
  · rw [lam_of_adj h hne]
    refine le_min ?_ ?_
    · have := eta_pi_le_piStar hP hR₀ v
      have : η ^ 2 * v.pi ≤ η * v.pi := by
        have : η ^ 2 ≤ η := by nlinarith
        exact mul_le_mul_of_nonneg_right this hv
      linarith
    · have h1 := eta_pi_le_piStar hP hR₀ w
      have h2 := pi_adj hP hR₀ h.symm
      calc η ^ 2 * v.pi = η * (η * v.pi) := by ring
        _ ≤ η * w.pi := mul_le_mul_of_nonneg_left h2 hη0.le
        _ ≤ w.piStar := h1
  · rw [lam_par, le_div_iff₀ h4]
    have h1 := eta_pi_le_piStar hP hR₀ v
    have h6 : η ^ 2 * η ^ 4 ≤ η := by
      rw [← pow_add]
      exact pow_le_of_le_one hη0.le hη1 (by norm_num)
    calc η ^ 2 * v.pi * η ^ 4 = (η ^ 2 * η ^ 4) * v.pi := by ring
      _ ≤ η * v.pi := mul_le_mul_of_nonneg_right h6 hv
      _ ≤ v.piStar := h1
  · rw [lam_comm, lam_par, le_div_iff₀ h4]
    have h1 := eta_pi_le_piStar hP hR₀ w
    have h2 := eta_mul_pi_par_le hP w
    have h6 : η ^ 2 * η ^ 4 ≤ η ^ 2 := by
      have : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le hη1
      nlinarith [sq_nonneg η]
    calc η ^ 2 * w.par.pi * η ^ 4 = (η ^ 2 * η ^ 4) * w.par.pi := by ring
      _ ≤ η ^ 2 * w.par.pi := mul_le_mul_of_nonneg_right h6 hv
      _ = η * (η * w.par.pi) := by ring
      _ ≤ η * w.pi := mul_le_mul_of_nonneg_left h2 hη0.le
      _ ≤ w.piStar := h1

/-- **(L2)**, at the other end: `λ(v, w) ≥ η² π(w)`. -/
theorem eta2_pi_le_lam' {v w : Vtx N} (h : v.Link w) (hne : v ≠ w) : η ^ 2 * w.pi ≤ v.lam w := by
  rw [lam_comm]
  exact eta2_pi_le_lam hP hR₀ h.symm (Ne.symm hne)

/-- `B_{4 r_{lev u}}(x_u) ⊆ B_ρ(z)`. -/
def Inside (z : Rd d) (ρ : ℝ) (u : Vtx N) : Prop :=
  {y | D.1 (u.pt, y) < 4 * rScale α R₀ u.lev} ⊆ {y | D.1 (z, y) < ρ}

theorem Inside.metric_lt {z : Rd d} {ρ : ℝ} {u : Vtx N} (h : Inside z ρ u) : D.1 (z, u.pt) < ρ := by
  have hu : D.1 (u.pt, u.pt) < 4 * rScale α R₀ u.lev := by
    rw [D.apply_self]
    have := hP.r_pos hR₀ u.lev
    linarith
  exact h hu

/-- A vertex of level `lev z + 1` within `r_{lev z}` of `z` has its ball inside `B_{2 r_{lev z}}(x_z)`. -/
theorem inside_of_le {z u : Vtx N} (hlev : u.lev = z.lev + 1) (h : D.1 (u.pt, z.pt) ≤ rScale α R₀ z.lev) :
    Inside z.pt (2 * rScale α R₀ z.lev) u := by
  intro y hy
  simp only [mem_ofPred_eq] at hy ⊢
  rw [hlev, hP.rScale_succ] at hy
  have t := D.apply_triangle z.pt u.pt y
  rw [D.apply_comm z.pt u.pt] at t
  have := hP.alpha_lt
  have := hP.r_pos hR₀ z.lev
  nlinarith

omit hP hR₀ in
/-- Along a horizontal walk all vertices have the level of the start. -/
theorem lev_of_mem_adj_walk {a : Vtx N} {l : List (Vtx N)} (hw : IsWalk Vtx.Adj a l) :
    ∀ u ∈ a :: l, u.lev = a.lev := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · rfl
    · rw [ih hw.2 u hu, hw.1.lev_eq]

/-- **LB1** A crossing pays a parent weight: a horizontal level-`(lev z + 1)` walk starting within `r_{lev z}` of `z`,
with all balls inside `B_{2r_{lev z}}(x_z)` except the last one, has `λ`-cost `≥ π_*(z)`. -/
theorem crossing_cost (hL : D.IsLength) [ProperSpace D.Space] {z h₀ x : Vtx N} {l₁ : List (Vtx N)}
    (hlev : h₀.lev = z.lev + 1) (hw : IsWalk Vtx.Adj h₀ (l₁ ++ [x]))
    (h0 : D.1 (h₀.pt, z.pt) ≤ rScale α R₀ z.lev)
    (hin : ∀ u ∈ h₀ :: l₁, Inside z.pt (2 * rScale α R₀ z.lev) u)
    (hout : ¬Inside z.pt (2 * rScale α R₀ z.lev) x) :
    z.piStar ≤ wcost Vtx.lam h₀ (l₁ ++ [x]) := by
  set R := rScale α R₀ z.lev with hRdef
  set r := rScale α R₀ (z.lev + 1) with hrdef
  have hr : r = α * R := hP.rScale_succ R₀ z.lev
  have hR : 0 < R := hP.r_pos hR₀ z.lev
  have hr0 : 0 < r := hP.r_pos hR₀ _
  have hα := hP.alpha_pos
  have hα' := hP.alpha_lt
  have hlevs := lev_of_mem_adj_walk hw
  -- every vertex of the walk is within `2R + 8r` of `z`
  have hdz : ∀ u ∈ h₀ :: (l₁ ++ [x]), D.1 (z.pt, u.pt) < 2 * R + 8 * r := by
    intro u hu
    by_cases hu' : u ∈ h₀ :: l₁
    · have := (hin u hu').metric_lt hP hR₀
      linarith
    · have hux : u = x := by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact absurd List.mem_cons_self hu'
        · rcases List.mem_append.1 hu with hu | hu
          · exact absurd (List.mem_cons_of_mem _ hu) hu'
          · simpa using hu
      subst hux
      have hwx := ((isWalk_append h₀ l₁ [u]).1 hw).2
      simp only [isWalk_cons, isWalk_nil, and_true] at hwx
      have he := (hin _ (wend_mem h₀ l₁)).metric_lt hP hR₀
      have hd := hwx.2
      have hel : (wend h₀ l₁).lev = z.lev + 1 := by
        rw [hlevs _ (by
          rcases List.mem_cons.1 (wend_mem h₀ l₁) with h | h
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)), hlev]
      rw [hel] at hd
      have t := D.apply_triangle z.pt (wend h₀ l₁).pt u.pt
      linarith
  -- `π_*(u) ≥ ρ_*(u) π_*(z)` along the walk
  have hstar : ∀ u ∈ h₀ :: (l₁ ++ [x]), u.rhoStar * z.piStar ≤ u.piStar := by
    intro u hu
    refine le_piStar hP hR₀ fun w hw => ?_
    have hwl : w.lev = z.lev + 1 := by rw [← hw.lev_eq, hlevs u hu, hlev]
    have hzw : z.Adj w.par := by
      refine ⟨by simp [hwl], ?_⟩
      have h1 := hdz u hu
      have h2 := hw.2
      rw [hlevs u hu, hlev] at h2
      have h3 := w.metric_par_le
      rw [hwl, add_sub_cancel_right] at h3
      have t1 := D.apply_triangle z.pt u.pt w.par.pt
      have t2 := D.apply_triangle u.pt w.pt w.par.pt
      nlinarith
    rw [pi_eq_rho_mul hP w]
    exact mul_le_mul (rhoStar_le hP hw) (piStar_le hP hzw) (piStar_nonneg hP hR₀ z) (rho_pos hP w).le
  -- remove the stays and apply (8.6)
  set l := l₁ ++ [x] with hldef
  set l' := wdedup h₀ l with hl'def
  have hw' := hw.wdedup
  have hend : wend h₀ l' = x := by
    rw [hl'def, wend_wdedup, hldef, wend_append]
    rfl
  have hcost : wcost Vtx.lam h₀ l' = wcost Vtx.lam h₀ l := wcost_wdedup lam_self h₀ l
  have hmem : ∀ i, vert h₀ l' i ∈ h₀ :: l := fun i => by
    rcases List.mem_cons.1 (vert_mem h₀ l' i) with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_wdedup h)
  have hadj : ∀ i < l'.length, (vert h₀ l' i).Adj (vert h₀ l' (i + 1)) := fun i hi => (hw'.vert i hi).1
  have hne : ∀ i < l'.length, vert h₀ l' i ≠ vert h₀ l' (i + 1) := fun i hi => (hw'.vert i hi).2
  have hj : z.lev + 1 - 1 = z.lev := add_sub_cancel_right _ _
  have h86 := one_le_sum_rhoStar hL hP hR₀ (j := z.lev + 1) z.pt (vert h₀ l') l'.length
    (by rw [vert_zero, hlev]) hadj
    (by
      rw [hj, vert_zero]
      exact ball_inter_nonempty_of_le hL (hP.r_pos hR₀ _) hR h0)
    (by
      rw [hj, vert_length, hend]
      have hxl : x.lev = z.lev + 1 := (hlevs x (by simp [hldef])).trans hlev
      intro hsub
      apply hout
      intro y hy
      rw [hxl] at hy
      exact hsub hy)
  rw [← hcost, wcost_eq_sum]
  have hz0 := piStar_nonneg hP hR₀ z
  calc z.piStar = z.piStar * 1 := (mul_one _).symm
    _ ≤ z.piStar * ∑ i ∈ Finset.range l'.length,
          min (vert h₀ l' i).rhoStar (vert h₀ l' (i + 1)).rhoStar := mul_le_mul_of_nonneg_left h86 hz0
    _ = ∑ i ∈ Finset.range l'.length,
          min ((vert h₀ l' i).rhoStar * z.piStar) ((vert h₀ l' (i + 1)).rhoStar * z.piStar) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, min_mul_of_nonneg _ _ hz0]
    _ ≤ ∑ i ∈ Finset.range l'.length, (vert h₀ l' i).lam (vert h₀ l' (i + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [lam_of_adj (hadj i hi') (hne i hi')]
        exact min_le_min (hstar _ (hmem i)) (hstar _ (hmem (i + 1)))

end Vtx

end ConformalDimension.Graph
