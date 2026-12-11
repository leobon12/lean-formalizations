import ConformalDimension.Graph.NetWeights
import ConformalDimension.Graph.GraphMetricWalks

/-!
# The weighted graph, its pseudometric `d_G`, and the upper bound of Lemma 8.3
(blueprint A §A8.2 Node A8.G, §A8.3; packet PA-34)

For a net system `N` (vertices `Vtx N`):

* links `v.Link w`: `v ∼ w` (this includes the "stay" `v = w`), or `w = p(v)`, or `v = p(w)`;
* lengths `v.ell w`: `0` if `v = w`, `π(v) + π(w)` otherwise; walks are `(start, list)` pairs (`Graph.IsWalk`), costs
  `Graph.wcost`;
* `v.dG w = inf{cost(γ) : γ a walk from v to w}`: a pseudometric (`dG_self`, `dG_comm`, `dG_triangle`, `dG_nonneg`),
  bounded by the cost of any walk (`dG_le_wcost`) and above any common lower bound of the costs (`le_dG`);
* `v.P w = max(π(anc_k v), π(anc_k w))` with `k = k(v, w)` (`Vtx.kLev`);
* **Lemma 8.3, upper bound** (`dG_le_P`): `d_G(v, w) ≤ (2 + 4/η) P(v, w)`, by the walk up to the ancestors of level
  `k(v, w)`, across, and down (`upList`; geometric sums via (W5)).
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

namespace Vtx

/-- **A8.G** Links: `v ∼ w` (which includes `v = w`), `w = p(v)` or `v = p(w)`. -/
def Link (v w : Vtx N) : Prop := v.Adj w ∨ w = v.par ∨ v = w.par

theorem Link.symm {v w : Vtx N} (h : v.Link w) : w.Link v := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem link_comm {v w : Vtx N} : v.Link w ↔ w.Link v := ⟨Link.symm, Link.symm⟩

theorem link_par (v : Vtx N) : v.Link v.par := Or.inr (Or.inl rfl)

theorem Adj.link {v w : Vtx N} (h : v.Adj w) : v.Link w := Or.inl h

/-- Levels change by at most one along a link. -/
theorem Link.lev_cases {v w : Vtx N} (h : v.Link w) :
    (v.Adj w ∧ v.lev = w.lev) ∨ (w = v.par ∧ w.lev = v.lev - 1) ∨ (v = w.par ∧ v.lev = w.lev - 1) := by
  rcases h with h | rfl | rfl
  · exact Or.inl ⟨h, h.lev_eq⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- A link between two vertices of the same level is horizontal. -/
theorem Link.adj_of_lev_eq {v w : Vtx N} (h : v.Link w) (hl : v.lev = w.lev) : v.Adj w := by
  rcases h.lev_cases with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · omega
  · omega

/-- A link from `v` to a vertex of level `lev v − 1` goes to the parent. -/
theorem Link.eq_par_of_lev {v w : Vtx N} (h : v.Link w) (hl : w.lev = v.lev - 1) : w = v.par := by
  rcases h.lev_cases with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · omega
  · exact h
  · omega

open Classical in
/-- **A8.G** Link lengths: `ℓ(v, v) = 0`, `ℓ(v, w) = π(v) + π(w)` for `v ≠ w`. -/
def ell (v w : Vtx N) : ℝ := if v = w then 0 else v.pi + w.pi

theorem ell_self (v : Vtx N) : v.ell v = 0 := by simp [ell]

theorem ell_of_ne {v w : Vtx N} (h : v ≠ w) : v.ell w = v.pi + w.pi := by simp [ell, h]

theorem ell_comm (v w : Vtx N) : v.ell w = w.ell v := by
  by_cases h : v = w
  · subst h; rfl
  · rw [ell_of_ne h, ell_of_ne (Ne.symm h), add_comm]

/-- **A8.G** The graph pseudometric: the infimum of the costs of the walks from `v` to `w`. -/
def dG (v w : Vtx N) : ℝ := sInf ((fun l => wcost Vtx.ell v l) '' {l | IsWalk Vtx.Link v l ∧ wend v l = w})

/-- `P(v, w) = max(π(anc_k v), π(anc_k w))`, `k = k(v, w)` (blueprint A §A8.3). -/
def P (v w : Vtx N) : ℝ := max (v.anc (v.kLev w)).pi (w.anc (v.kLev w)).pi

/-- The walk `p(v), p²(v), …, pⁿ(v)` up the ancestor line. -/
def upList : Vtx N → ℕ → List (Vtx N)
  | _, 0 => []
  | v, n + 1 => v.par :: upList v.par n

theorem wend_upList (v : Vtx N) (n : ℕ) : wend v (upList v n) = Vtx.par^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [upList, wend_cons, ih, Function.iterate_succ_apply]

theorem isWalk_upList (v : Vtx N) (n : ℕ) : IsWalk Vtx.Link v (upList v n) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih => exact ⟨link_par v, ih v.par⟩

variable (hP : ParamsA α ζ η)
include hP

theorem ell_nonneg (v w : Vtx N) : 0 ≤ v.ell w := by
  by_cases h : v = w
  · rw [h, ell_self]
  · rw [ell_of_ne h]
    exact add_nonneg (pi_pos hP v).le (pi_pos hP w).le

theorem ell_le (v w : Vtx N) : v.ell w ≤ v.pi + w.pi := by
  by_cases h : v = w
  · rw [h, ell_self]
    exact add_nonneg (pi_pos hP w).le (pi_pos hP w).le
  · rw [ell_of_ne h]

/-- The cost of the walk up the ancestor line: `η cost + 2π(v) ≤ 2π(pⁿ v)` (geometric sums, (W5)). -/
theorem wcost_upList_le (hR₀ : 0 < R₀) (v : Vtx N) (n : ℕ) :
    η * wcost Vtx.ell v (upList v n) + 2 * v.pi ≤ 2 * (Vtx.par^[n] v).pi := by
  induction n generalizing v with
  | zero => simp [upList]
  | succ n ih =>
    have h1 := ih v.par
    rw [← Function.iterate_succ_apply] at h1
    simp only [upList, wcost_cons]
    rw [ell_of_ne (par_ne v).symm]
    have hu := pi_le_mul_pi_par hP hR₀ v
    have hp := pi_pos hP v.par
    have hη0 := hP.eta_pos
    have hη1 := hP.eta_lt_one
    have h2 : (2 + η) * v.pi ≤ (2 + η) * ((1 - η) * v.par.pi) := mul_le_mul_of_nonneg_left hu (by linarith)
    have h3 : 0 ≤ η * η * v.par.pi := mul_nonneg (mul_nonneg hη0.le hη0.le) hp.le
    have e : Vtx.par^[n.succ] v = Vtx.par^[n + 1] v := rfl
    rw [e] at h1
    nlinarith

theorem bddBelow_costs (v w : Vtx N) :
    BddBelow ((fun l => wcost Vtx.ell v l) '' {l | IsWalk Vtx.Link v l ∧ wend v l = w}) :=
  ⟨0, by rintro _ ⟨l, -, rfl⟩; exact wcost_nonneg (ell_nonneg hP) v l⟩

theorem dG_le_wcost {v w : Vtx N} {l : List (Vtx N)} (hl : IsWalk Vtx.Link v l) (he : wend v l = w) :
    v.dG w ≤ wcost Vtx.ell v l :=
  csInf_le (bddBelow_costs hP v w) ⟨l, ⟨hl, he⟩, rfl⟩

/-- **Lemma 8.3, the walk of the upper bound**: up to `anc_k v`, across to `anc_k w`, down to `w`;
its cost is `≤ (2 + 4/η) P(v, w)`. -/
theorem exists_walk_le (hR₀ : 0 < R₀) (v w : Vtx N) :
    ∃ l, IsWalk Vtx.Link v l ∧ wend v l = w ∧ wcost Vtx.ell v l ≤ (2 + 4 / η) * v.P w := by
  have hη0 := hP.eta_pos
  set k := v.kLev w with hk
  obtain ⟨hkmin, hadj⟩ := kLev_spec hP hR₀ v w
  rw [← hk] at hkmin hadj
  set n₁ := (v.lev - k).toNat
  set n₂ := (w.lev - k).toNat
  set a := v.anc k with ha
  set b := w.anc k with hb
  have hwa : wend v (upList v n₁) = a := wend_upList v n₁
  have hwb : wend w (upList w n₂) = b := wend_upList w n₂
  refine ⟨upList v n₁ ++ (b :: wrev w (upList w n₂)), ?_, ?_, ?_⟩
  · rw [isWalk_append, hwa]
    refine ⟨isWalk_upList v n₁, hadj.link, ?_⟩
    have := isWalk_wrev (fun (x y : Vtx N) (h : x.Link y) => h.symm) (isWalk_upList w n₂)
    rwa [hwb] at this
  · rw [wend_append, hwa, wend_cons, ← hwb, wend_wrev]
  · rw [wcost_append, hwa, wcost_cons]
    have hrev : wcost Vtx.ell b (wrev w (upList w n₂)) = wcost Vtx.ell w (upList w n₂) := by
      rw [← wcost_wrev ell_comm w (upList w n₂), hwb]
    rw [hrev]
    have h1 := wcost_upList_le hP hR₀ v n₁
    have h2 := wcost_upList_le hP hR₀ w n₂
    have h3 := ell_le hP a b
    have hva := (pi_pos hP v).le
    have hwb' := (pi_pos hP w).le
    have hPa : a.pi ≤ v.P w := le_max_left _ _
    have hPb : b.pi ≤ v.P w := le_max_right _ _
    change η * wcost Vtx.ell v (upList v n₁) + 2 * v.pi ≤ 2 * a.pi at h1
    change η * wcost Vtx.ell w (upList w n₂) + 2 * w.pi ≤ 2 * b.pi at h2
    have hc1 : wcost Vtx.ell v (upList v n₁) ≤ 2 / η * v.P w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη0]
      nlinarith
    have hc2 : wcost Vtx.ell w (upList w n₂) ≤ 2 / η * v.P w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη0]
      nlinarith
    have : (2 + 4 / η) * v.P w = 2 / η * v.P w + 2 * v.P w + 2 / η * v.P w := by ring
    rw [this]
    linarith

theorem exists_walk (hR₀ : 0 < R₀) (v w : Vtx N) : ∃ l, IsWalk Vtx.Link v l ∧ wend v l = w :=
  let ⟨l, h1, h2, _⟩ := exists_walk_le hP hR₀ v w
  ⟨l, h1, h2⟩

theorem le_dG (hR₀ : 0 < R₀) {v w : Vtx N} {c : ℝ}
    (h : ∀ l, IsWalk Vtx.Link v l → wend v l = w → c ≤ wcost Vtx.ell v l) : c ≤ v.dG w := by
  obtain ⟨l, hl, he⟩ := exists_walk hP hR₀ v w
  exact le_csInf ⟨_, l, ⟨hl, he⟩, rfl⟩ (by rintro _ ⟨l, ⟨hl, he⟩, rfl⟩; exact h l hl he)

theorem dG_nonneg (hR₀ : 0 < R₀) (v w : Vtx N) : 0 ≤ v.dG w :=
  le_dG hP hR₀ fun l _ _ => wcost_nonneg (ell_nonneg hP) v l

theorem dG_self (hR₀ : 0 < R₀) (v : Vtx N) : v.dG v = 0 :=
  le_antisymm (by simpa using dG_le_wcost hP (v := v) (l := []) trivial rfl) (dG_nonneg hP hR₀ v v)

theorem dG_le_comm (hR₀ : 0 < R₀) (v w : Vtx N) : v.dG w ≤ w.dG v := by
  refine le_dG hP hR₀ fun l hl he => ?_
  have h1 := isWalk_wrev (fun (x y : Vtx N) (h : x.Link y) => h.symm) hl
  rw [he] at h1
  have h2 : wend v (wrev w l) = w := by rw [← he, wend_wrev]
  calc v.dG w ≤ wcost Vtx.ell v (wrev w l) := dG_le_wcost hP h1 h2
    _ = wcost Vtx.ell w l := by rw [← he, wcost_wrev ell_comm]

theorem dG_comm (hR₀ : 0 < R₀) (v w : Vtx N) : v.dG w = w.dG v :=
  le_antisymm (dG_le_comm hP hR₀ v w) (dG_le_comm hP hR₀ w v)

theorem dG_triangle (hR₀ : 0 < R₀) (u v w : Vtx N) : u.dG w ≤ u.dG v + v.dG w := by
  have key : ∀ l₂, IsWalk Vtx.Link v l₂ → wend v l₂ = w → u.dG w - wcost Vtx.ell v l₂ ≤ u.dG v := by
    intro l₂ hl₂ he₂
    refine le_dG hP hR₀ fun l₁ hl₁ he₁ => ?_
    have hw : IsWalk Vtx.Link u (l₁ ++ l₂) := (isWalk_append _ _ _).2 ⟨hl₁, he₁ ▸ hl₂⟩
    have he : wend u (l₁ ++ l₂) = w := by rw [wend_append, he₁, he₂]
    have := dG_le_wcost hP hw he
    rw [wcost_append, he₁] at this
    linarith
  have : u.dG w - u.dG v ≤ v.dG w := le_dG hP hR₀ fun l₂ hl₂ he₂ => by
    have := key l₂ hl₂ he₂
    linarith
  linarith

/-- **Lemma 8.3, upper bound**: `d_G(v, w) ≤ (2 + 4/η) P(v, w)`. -/
theorem dG_le_P (hR₀ : 0 < R₀) (v w : Vtx N) : v.dG w ≤ (2 + 4 / η) * v.P w := by
  obtain ⟨l, hl, he, hc⟩ := exists_walk_le hP hR₀ v w
  exact (dG_le_wcost hP hl he).trans hc

end Vtx

end ConformalDimension.Graph
