import ConformalDimension.Graph.Lemma83Aux

/-!
# Lemma 8.3, lower bound: the walk surgery (blueprint A §A8.3 LB2–LB8; packet PA-34)

All costs are `λ`-costs (`Vtx.lam`); walks are `(start, list)` pairs with links `Vtx.Link`, stays allowed.

* **LB2/LB3** (`proj_or`, by strong induction with greedy crossings): a horizontal level-`(n+1)` walk `h` from `h₀`, and a
  level-`n` vertex `a` with `D(x_{h₀}, x_a) ≤ r_n`: either a horizontal level-`n` walk from `a` to `p(end h)` costs
  `≤ cost(h)`, or `D(x_a, x_{end h}) < 2 r_n`. Consequences `proj_par` (with `a = p(h₀)`, paying at most the extra link
  `λ(end h, p(end h))`) and `proj_par_of_not_adj` (no extra cost when `p(h₀) ≁ p(end h)`);
* **LB4** (`flatten`, Claim A): a walk whose entries have level `≥ n` and whose endpoints have level `n` can be replaced by a
  horizontal level-`n` walk with the same endpoints and no greater cost;
* **LB5** (`proj_fine`): a walk from `v` to a coarser vertex can be replaced by a walk from `p(v)`;
* **LB6** (`proj_both`): between two vertices of one level with non-neighbouring parents, by a walk between the parents;
* **LB7** (`reduce`, Claim D): with `k = k(v, w)`, by a walk between `anc_{k+1} v` and `anc_{k+1} w`;
* **LB8** (`lower_lam`): every walk from `v` to `w ≠ v` has `λ`-cost `≥ η³ P(v, w)` (first/last non-trivial links,
  `first_link`, `last_link`, `two_links`); with (L1): **`η⁷ P(v, w) ≤ d_G(v, w)`** (`eta7_P_le_dG`).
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

variable (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
include hP hR₀

/-- Parents of two level-`j` vertices whose centres are within `2 r_{j−1}` of the first parent are neighbours. -/
theorem adj_par_par_of_lt {h₀ e : Vtx N} (hel : e.lev = h₀.lev)
    (hfar : D.1 (h₀.par.pt, e.pt) < 2 * rScale α R₀ h₀.par.lev) : h₀.par.Adj e.par := by
  refine ⟨by simp [hel], ?_⟩
  have h3 := e.metric_par_le
  rw [hel] at h3
  have t := D.apply_triangle h₀.par.pt e.pt e.par.pt
  simp only [lev_par] at hfar ⊢
  have := hP.r_pos hR₀ (h₀.lev - 1)
  linarith

/-- **LB2/LB3** (greedy crossings): either a horizontal level-`n` walk from `a` to `p(end h)` of `λ`-cost
`≤ cost(h)`, or `D(x_a, x_{end h}) < 2 r_n`. -/
theorem proj_or (hL : D.IsLength) [ProperSpace D.Space] (m : ℕ) :
    ∀ (h₀ : Vtx N) (l : List (Vtx N)), l.length = m → IsWalk Vtx.Adj h₀ l →
      ∀ a : Vtx N, h₀.lev = a.lev + 1 → D.1 (h₀.pt, a.pt) ≤ rScale α R₀ a.lev →
      (∃ g, IsWalk Vtx.Adj a g ∧ wend a g = (wend h₀ l).par ∧ wcost Vtx.lam a g ≤ wcost Vtx.lam h₀ l) ∨
        D.1 (a.pt, (wend h₀ l).pt) < 2 * rScale α R₀ a.lev := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro h₀ l hlen hw a hlev hda
  have hR : 0 < rScale α R₀ a.lev := hP.r_pos hR₀ _
  have h8r : 8 * rScale α R₀ (a.lev + 1) < rScale α R₀ a.lev := by
    rw [hP.rScale_succ]
    have := hP.alpha_lt
    nlinarith
  have hlevs := lev_of_mem_adj_walk hw
  have hh₀ : Inside a.pt (2 * rScale α R₀ a.lev) h₀ := inside_of_le hP hR₀ hlev hda
  by_cases hall : ∀ u ∈ l, Inside a.pt (2 * rScale α R₀ a.lev) u
  · right
    have hin : Inside a.pt (2 * rScale α R₀ a.lev) (wend h₀ l) := by
      rcases List.mem_cons.1 (wend_mem h₀ l) with h | h
      · rw [h]; exact hh₀
      · exact hall _ h
    exact hin.metric_lt hP hR₀
  · left
    push Not at hall
    obtain ⟨l₁, x, l₂, rfl, hx, hl₁⟩ := List.exists_first hall
    have hin₁ : ∀ u ∈ h₀ :: l₁, Inside a.pt (2 * rScale α R₀ a.lev) u := by
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hh₀
      · exact not_not.1 (hl₁ u hu)
    have hsplit : l₁ ++ x :: l₂ = (l₁ ++ [x]) ++ l₂ := by simp
    have hlen₂ : l₂.length < m := by rw [← hlen]; simp; omega
    rw [hsplit] at hw hlevs ⊢
    have hw₁ := ((isWalk_append _ _ _).1 hw).1
    have hwend₁ : wend h₀ (l₁ ++ [x]) = x := by rw [wend_append]; rfl
    have hw₂ : IsWalk Vtx.Adj x l₂ := by
      have := ((isWalk_append _ _ _).1 hw).2
      rwa [hwend₁] at this
    have hcross := crossing_cost hP hR₀ hL hlev hw₁ hda hin₁ hx
    rw [wend_append, hwend₁, wcost_append, hwend₁]
    have hxl : x.lev = a.lev + 1 := (hlevs x (by simp)).trans hlev
    have ha₁l : x.par.lev = a.lev := by simp [hxl]
    have hxa₁ : D.1 (x.pt, x.par.pt) ≤ rScale α R₀ a.lev := by
      have := x.metric_par_le
      rwa [hxl, add_sub_cancel_right] at this
    -- `D(a, x) < 2r_n + 8r_{n+1}` via the predecessor `e` of `x`
    have hee : Inside a.pt (2 * rScale α R₀ a.lev) (wend h₀ l₁) := hin₁ _ (wend_mem h₀ l₁)
    have hex : (wend h₀ l₁).Adj x := ((isWalk_append h₀ l₁ [x]).1 hw₁).2.1
    have hel : (wend h₀ l₁).lev = a.lev + 1 := by
      rw [← hex.lev_eq] at hxl
      exact hxl
    have hdax : D.1 (a.pt, x.pt) < 2 * rScale α R₀ a.lev + 8 * rScale α R₀ (a.lev + 1) := by
      have h1 := hee.metric_lt hP hR₀
      have h2 := hex.2
      rw [hel] at h2
      have t := D.apply_triangle a.pt (wend h₀ l₁).pt x.pt
      linarith
    have haa₁ : a.Adj x.par := by
      refine ⟨ha₁l.symm, ?_⟩
      have t := D.apply_triangle a.pt x.pt x.par.pt
      linarith
    rcases ih l₂.length hlen₂ x l₂ rfl hw₂ x.par (by rw [hxl, ha₁l]) (by rw [ha₁l]; exact hxa₁) with
      ⟨g', hg', hg'e, hg'c⟩ | hfar
    · refine ⟨x.par :: g', ⟨haa₁, hg'⟩, by simpa using hg'e, ?_⟩
      simp only [wcost_cons]
      have := lam_adj_le_piStar hP hR₀ haa₁
      linarith
    · have hwl : (wend x l₂).lev = a.lev + 1 := (lev_of_mem_adj_walk hw₂ _ (wend_mem x l₂)).trans hxl
      have hab : a.Adj (wend x l₂).par := by
        refine ⟨by simp [hwl], ?_⟩
        have h3 := (wend x l₂).metric_par_le
        rw [hwl, add_sub_cancel_right] at h3
        rw [ha₁l] at hfar
        have t1 := D.apply_triangle a.pt x.pt x.par.pt
        have t2 := D.apply_triangle a.pt x.par.pt (wend x l₂).pt
        have t3 := D.apply_triangle a.pt (wend x l₂).pt (wend x l₂).par.pt
        linarith
      refine ⟨[(wend x l₂).par], ⟨hab, trivial⟩, rfl, ?_⟩
      simp only [wcost_cons, wcost_nil, add_zero]
      have := lam_adj_le_piStar hP hR₀ hab
      have := wcost_nonneg (lam_nonneg hP hR₀) x l₂
      linarith

/-- **LB3** with `a = p(h₀)`: a horizontal walk `h` from `h₀` projects to a horizontal walk from `p(h₀)` to
`p(end h)` of cost `≤ cost(h) + λ(end h, p(end h))`. -/
theorem proj_par (hL : D.IsLength) [ProperSpace D.Space] {h₀ : Vtx N} {h : List (Vtx N)}
    (hw : IsWalk Vtx.Adj h₀ h) :
    ∃ g, IsWalk Vtx.Adj h₀.par g ∧ wend h₀.par g = (wend h₀ h).par ∧
      wcost Vtx.lam h₀.par g ≤ wcost Vtx.lam h₀ h + (wend h₀ h).lam (wend h₀ h).par := by
  have hlev : h₀.lev = h₀.par.lev + 1 := by simp
  have hd : D.1 (h₀.pt, h₀.par.pt) ≤ rScale α R₀ h₀.par.lev := h₀.metric_par_le
  rcases proj_or hP hR₀ hL h.length h₀ h rfl hw h₀.par hlev hd with ⟨g, hg, hge, hgc⟩ | hfar
  · exact ⟨g, hg, hge, by linarith [lam_nonneg hP hR₀ (wend h₀ h) (wend h₀ h).par]⟩
  · have hel : (wend h₀ h).lev = h₀.lev := lev_of_mem_adj_walk hw _ (wend_mem h₀ h)
    have hab := adj_par_par_of_lt hP hR₀ hel hfar
    refine ⟨[(wend h₀ h).par], ⟨hab, trivial⟩, rfl, ?_⟩
    simp only [wcost_cons, wcost_nil, add_zero]
    have h1 := lam_adj_le_pi hP hR₀ hab
    have h2 := pi_par_le_lam hP hR₀ (wend h₀ h)
    have h3 := wcost_nonneg (lam_nonneg hP hR₀) h₀ h
    linarith

/-- **LB3**, Step 4 form: if `p(h₀) ≁ p(end h)`, the projection costs at most `cost(h)`. -/
theorem proj_par_of_not_adj (hL : D.IsLength) [ProperSpace D.Space] {h₀ : Vtx N} {h : List (Vtx N)}
    (hw : IsWalk Vtx.Adj h₀ h) (hna : ¬h₀.par.Adj (wend h₀ h).par) :
    ∃ g, IsWalk Vtx.Adj h₀.par g ∧ wend h₀.par g = (wend h₀ h).par ∧
      wcost Vtx.lam h₀.par g ≤ wcost Vtx.lam h₀ h := by
  have hlev : h₀.lev = h₀.par.lev + 1 := by simp
  have hd : D.1 (h₀.pt, h₀.par.pt) ≤ rScale α R₀ h₀.par.lev := h₀.metric_par_le
  rcases proj_or hP hR₀ hL h.length h₀ h rfl hw h₀.par hlev hd with hg | hfar
  · exact hg
  · exact absurd (adj_par_par_of_lt hP hR₀ (lev_of_mem_adj_walk hw _ (wend_mem h₀ h)) hfar) hna

/-- **LB4** (Claim A): removing excursions above level `n`. -/
theorem flatten (hL : D.IsLength) [ProperSpace D.Space] (m : ℕ) :
    ∀ (n : ℤ) (a : Vtx N) (l : List (Vtx N)), l.length = m → IsWalk Vtx.Link a l → a.lev = n →
      (wend a l).lev = n → (∀ u ∈ l, n ≤ u.lev) →
      ∃ g, IsWalk Vtx.Adj a g ∧ wend a g = wend a l ∧ wcost Vtx.lam a g ≤ wcost Vtx.lam a l := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n a l hlen hw ha he hge
  cases l with
  | nil => exact ⟨[], trivial, rfl, le_rfl⟩
  | cons u₁ l' =>
    obtain ⟨hlink, hw'⟩ := hw
    have hlen' : l'.length < m := by rw [← hlen]; simp
    have hge₁ : n ≤ u₁.lev := hge u₁ List.mem_cons_self
    by_cases hu : u₁.lev = n
    · have hadj : a.Adj u₁ := hlink.adj_of_lev_eq (by rw [ha, hu])
      obtain ⟨g, hg, hge', hgc⟩ := ih l'.length hlen' n u₁ l' rfl hw' hu (by simpa using he)
        (fun u hu' => hge u (List.mem_cons_of_mem _ hu'))
      refine ⟨u₁ :: g, ⟨hadj, hg⟩, by simpa using hge', ?_⟩
      simp only [wcost_cons]
      linarith
    · have hu1 : u₁.lev = n + 1 ∧ a = u₁.par := by
        rcases hlink.lev_cases with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h⟩
        · omega
        · omega
        · exact ⟨by omega, h1⟩
      obtain ⟨hu1, rfl⟩ := hu1
      simp only [wend_cons] at he
      -- the first return to level `n`
      have hex : ∃ y ∈ l', y.lev = n := by
        by_contra hno
        push Not at hno
        rcases List.mem_cons.1 (wend_mem u₁ l') with h | h
        · rw [h] at he; omega
        · exact hno _ h he
      obtain ⟨l₁, b, l₂, rfl, hb, hl₁⟩ := List.exists_first hex
      have hw₁ : IsWalk Vtx.Link u₁ l₁ := ((isWalk_append _ _ _).1 hw').1
      have hw₂' : IsWalk Vtx.Link (wend u₁ l₁) (b :: l₂) := ((isWalk_append _ _ _).1 hw').2
      have hge' : ∀ y ∈ l₁, n + 1 ≤ y.lev := fun y hy => by
        have h1 := hge y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
        have h2 := hl₁ y hy
        omega
      have hel : n + 1 ≤ (wend u₁ l₁).lev := by
        rcases List.mem_cons.1 (wend_mem u₁ l₁) with h | h
        · rw [h, hu1]
        · exact hge' _ h
      have heb : b = (wend u₁ l₁).par ∧ (wend u₁ l₁).lev = n + 1 := by
        rcases hw₂'.1.lev_cases with ⟨-, h⟩ | ⟨h1, h⟩ | ⟨-, h⟩
        · omega
        · exact ⟨h1, by omega⟩
        · omega
      obtain ⟨hbe, hel'⟩ := heb
      -- flatten the excursion at level `n + 1`
      obtain ⟨h, hh, hhe, hhc⟩ := ih l₁.length (by rw [← hlen]; simp only [List.length_cons, List.length_append]; omega) (n + 1) u₁ l₁ rfl hw₁ hu1 hel'
        hge'
      -- project it to level `n`
      obtain ⟨g₁, hg₁, hg₁e, hg₁c⟩ := proj_par hP hR₀ hL hh
      rw [hhe, ← hbe] at hg₁e hg₁c
      -- the rest at level `n`
      have hwb : (wend b l₂).lev = n := by
        rw [wend_append, wend_cons] at he
        exact he
      obtain ⟨g₂, hg₂, hg₂e, hg₂c⟩ := ih l₂.length (by rw [← hlen]; simp only [List.length_cons, List.length_append]; omega) n b l₂ rfl hw₂'.2 hb hwb
        (fun y hy => hge y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hy))))
      refine ⟨g₁ ++ g₂, (isWalk_append _ _ _).2 ⟨hg₁, by rw [hg₁e]; exact hg₂⟩, ?_, ?_⟩
      · simp only [wend_append, wend_cons, hg₁e, hg₂e]
      · rw [wcost_append, hg₁e, wcost_cons, wcost_append, wcost_cons]
        have := lam_nonneg hP hR₀ u₁.par u₁
        linarith

/-- **LB5** (Step 3): a walk from `v` to a coarser vertex can be replaced by a walk from `p(v)` of no greater cost. -/
theorem proj_fine (hL : D.IsLength) [ProperSpace D.Space] {v : Vtx N} {l : List (Vtx N)}
    (hw : IsWalk Vtx.Link v l) (hlev : (wend v l).lev < v.lev) :
    ∃ g, IsWalk Vtx.Link v.par g ∧ wend v.par g = wend v l ∧ wcost Vtx.lam v.par g ≤ wcost Vtx.lam v l := by
  have hex : ∃ y ∈ l, y.lev < v.lev :=
    ⟨wend v l, wend_mem_of_ne (fun h => by rw [h] at hlev; omega), hlev⟩
  obtain ⟨l₁, x, l₂, rfl, hx, hl₁⟩ := List.exists_first hex
  have hw₁ : IsWalk Vtx.Link v l₁ := ((isWalk_append _ _ _).1 hw).1
  have hw₂' : IsWalk Vtx.Link (wend v l₁) (x :: l₂) := ((isWalk_append _ _ _).1 hw).2
  have hge : ∀ u ∈ l₁, v.lev ≤ u.lev := fun u hu => not_lt.1 (hl₁ u hu)
  have hel : v.lev ≤ (wend v l₁).lev := by
    rcases List.mem_cons.1 (wend_mem v l₁) with h | h
    · rw [h]
    · exact hge _ h
  have hxe : x = (wend v l₁).par ∧ (wend v l₁).lev = v.lev := by
    rcases hw₂'.1.lev_cases with ⟨-, h⟩ | ⟨h1, h⟩ | ⟨-, h⟩
    · omega
    · exact ⟨h1, by omega⟩
    · omega
  obtain ⟨hx', hel'⟩ := hxe
  obtain ⟨h, hh, hhe, hhc⟩ := flatten hP hR₀ hL l₁.length v.lev v l₁ rfl hw₁ rfl hel' hge
  obtain ⟨g₁, hg₁, hg₁e, hg₁c⟩ := proj_par hP hR₀ hL hh
  rw [hhe, ← hx'] at hg₁e hg₁c
  refine ⟨g₁ ++ l₂, (isWalk_append _ _ _).2 ⟨hg₁.mono fun _ _ h => h.link, by rw [hg₁e]; exact hw₂'.2⟩, ?_, ?_⟩
  · rw [wend_append, hg₁e, wend_append, wend_cons]
  · rw [wcost_append, hg₁e, wcost_append, wcost_cons]
    linarith

/-- **LB6** (Step 4): a walk between two vertices of one level whose parents are not neighbours can be replaced by a
walk between the parents of no greater cost. -/
theorem proj_both (hL : D.IsLength) [ProperSpace D.Space] {v : Vtx N} {l : List (Vtx N)}
    (hw : IsWalk Vtx.Link v l) (hlev : (wend v l).lev = v.lev) (hna : ¬v.par.Adj (wend v l).par) :
    ∃ g, IsWalk Vtx.Link v.par g ∧ wend v.par g = (wend v l).par ∧
      wcost Vtx.lam v.par g ≤ wcost Vtx.lam v l := by
  by_cases hlow : ∃ u ∈ l, u.lev < v.lev
  · obtain ⟨u, hu, hul⟩ := hlow
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
    have hsplit : s ++ u :: t = (s ++ [u]) ++ t := by simp
    rw [hsplit] at hw hlev hna ⊢
    have hw₁ := ((isWalk_append _ _ _).1 hw).1
    have hwe₁ : wend v (s ++ [u]) = u := by rw [wend_append]; rfl
    have hw₂ : IsWalk Vtx.Link u t := by
      have := ((isWalk_append _ _ _).1 hw).2
      rwa [hwe₁] at this
    obtain ⟨g₁, hg₁, hg₁e, hg₁c⟩ := proj_fine hP hR₀ hL hw₁ (by rw [hwe₁]; exact hul)
    rw [hwe₁] at hg₁e
    have hwe : wend v ((s ++ [u]) ++ t) = wend u t := by rw [wend_append, hwe₁]
    rw [hwe] at hlev hna ⊢
    rw [wcost_append, hwe₁]
    -- the final segment, reversed: from `wend u t` to `u`
    have hr := isWalk_wrev (fun (x y : Vtx N) (h : x.Link y) => h.symm) hw₂
    obtain ⟨g₂, hg₂, hg₂e, hg₂c⟩ := proj_fine hP hR₀ hL hr (by rw [wend_wrev, hlev]; exact hul)
    rw [wend_wrev] at hg₂e
    rw [wcost_wrev lam_comm u t] at hg₂c
    have hr₂ := isWalk_wrev (fun (x y : Vtx N) (h : x.Link y) => h.symm) hg₂
    rw [hg₂e] at hr₂
    have hc₂ : wcost Vtx.lam u (wrev (wend u t).par g₂) = wcost Vtx.lam (wend u t).par g₂ := by
      have := wcost_wrev lam_comm (wend u t).par g₂
      rwa [hg₂e] at this
    have he₂ : wend u (wrev (wend u t).par g₂) = (wend u t).par := by
      have := wend_wrev (wend u t).par g₂
      rwa [hg₂e] at this
    refine ⟨g₁ ++ wrev (wend u t).par g₂, (isWalk_append _ _ _).2 ⟨hg₁, by rw [hg₁e]; exact hr₂⟩, ?_, ?_⟩
    · rw [wend_append, hg₁e, he₂]
    · rw [wcost_append, hg₁e, hc₂]
      linarith
  · push Not at hlow
    obtain ⟨h, hh, hhe, hhc⟩ := flatten hP hR₀ hL l.length v.lev v l rfl hw rfl hlev hlow
    obtain ⟨g, hg, hge, hgc⟩ := proj_par_of_not_adj hP hR₀ hL hh (by rw [hhe]; exact hna)
    rw [hhe] at hge
    exact ⟨g, hg.mono fun _ _ h => h.link, hge, hgc.trans hhc⟩

/-- **LB7** (Claim D): if no ancestors of levels in `(k, min(lev v, lev w)]` are neighbours, a walk from `v` to `w`
can be replaced by a walk from `anc_{k+1} v` to `anc_{k+1} w` of no greater cost. -/
theorem reduce (hL : D.IsLength) [ProperSpace D.Space] (k : ℤ) (m : ℕ) :
    ∀ (v : Vtx N) (l : List (Vtx N)), ((v.lev - (k + 1)) + ((wend v l).lev - (k + 1))).toNat = m →
      k < v.lev → k < (wend v l).lev →
      (∀ i, k < i → i ≤ min v.lev (wend v l).lev → ¬(v.anc i).Adj ((wend v l).anc i)) →
      IsWalk Vtx.Link v l →
      ∃ g, IsWalk Vtx.Link (v.anc (k + 1)) g ∧ wend (v.anc (k + 1)) g = (wend v l).anc (k + 1) ∧
        wcost Vtx.lam (v.anc (k + 1)) g ≤ wcost Vtx.lam v l := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro v l hm hkv hkw hna hw
  rcases lt_trichotomy (wend v l).lev v.lev with hlt | heq | hgt
  · -- `v` is finer: project it
    obtain ⟨g₁, hg₁, hg₁e, hg₁c⟩ := proj_fine hP hR₀ hL hw hlt
    have hmeas : ((v.par.lev - (k + 1)) + ((wend v.par g₁).lev - (k + 1))).toNat < m := by
      rw [hg₁e, lev_par]; omega
    have hk1 : k + 1 ≤ v.lev - 1 := by omega
    obtain ⟨g, hg, hge, hgc⟩ := ih _ hmeas v.par g₁ rfl (by rw [lev_par]; omega) (by rw [hg₁e]; exact hkw)
      (fun i hi1 hi2 => by
        rw [hg₁e] at hi2 ⊢
        rw [lev_par] at hi2
        have hi3 : i ≤ v.lev - 1 := hi2.trans (min_le_left _ _)
        have hi4 : i ≤ (wend v l).lev := hi2.trans (min_le_right _ _)
        rw [anc_par (k := i) (v := v) hi3]
        exact hna i hi1 (le_min (by omega) hi4)) hg₁
    rw [hg₁e] at hge
    rw [anc_par (k := k + 1) (v := v) hk1] at hg hge hgc
    exact ⟨g, hg, hge, hgc.trans hg₁c⟩
  · by_cases hk1 : v.lev = k + 1
    · have hv : v.anc (k + 1) = v := by rw [← hk1, anc_self]
      have hw' : (wend v l).anc (k + 1) = wend v l := by
        rw [show k + 1 = (wend v l).lev by omega, anc_self]
      exact ⟨l, by rwa [hv], by rw [hv, hw'], by rw [hv]⟩
    · -- same level `> k + 1`: project both ends
      have hna' : ¬v.par.Adj (wend v l).par := by
        have := hna (v.lev - 1) (by omega) (by omega)
        rwa [anc_lev_sub_one, ← heq, anc_lev_sub_one] at this
      obtain ⟨g₁, hg₁, hg₁e, hg₁c⟩ := proj_both hP hR₀ hL hw heq hna'
      have hmeas : ((v.par.lev - (k + 1)) + ((wend v.par g₁).lev - (k + 1))).toNat < m := by
        rw [hg₁e, lev_par, lev_par]; omega
      have hkv1 : k + 1 ≤ v.lev - 1 := by omega
      have hkw1 : k + 1 ≤ (wend v l).lev - 1 := by omega
      obtain ⟨g, hg, hge, hgc⟩ := ih _ hmeas v.par g₁ rfl (by rw [lev_par]; omega)
        (by rw [hg₁e, lev_par]; omega)
        (fun i hi1 hi2 => by
          rw [hg₁e] at hi2 ⊢
          rw [lev_par, lev_par] at hi2
          have hi3 : i ≤ v.lev - 1 := hi2.trans (min_le_left _ _)
          have hi4 : i ≤ (wend v l).lev - 1 := hi2.trans (min_le_right _ _)
          rw [anc_par (k := i) (v := v) hi3, anc_par (k := i) (v := wend v l) hi4]
          exact hna i hi1 (le_min (by omega) (by omega))) hg₁
      rw [hg₁e] at hge
      rw [anc_par (k := k + 1) (v := v) hkv1] at hg hge hgc
      rw [anc_par (k := k + 1) (v := wend v l) hkw1] at hge
      exact ⟨g, hg, hge, hgc.trans hg₁c⟩
  · -- `wend v l` is finer: reverse, project, reverse back
    have hr := isWalk_wrev (fun (x y : Vtx N) (h : x.Link y) => h.symm) hw
    obtain ⟨g₁, hg₁, hg₁e, hg₁c⟩ := proj_fine hP hR₀ hL hr (by rw [wend_wrev]; exact hgt)
    rw [wend_wrev] at hg₁e
    rw [wcost_wrev lam_comm v l] at hg₁c
    have hr₁ := isWalk_wrev (fun (x y : Vtx N) (h : x.Link y) => h.symm) hg₁
    rw [hg₁e] at hr₁
    have he₁ : wend v (wrev (wend v l).par g₁) = (wend v l).par := by
      have := wend_wrev (wend v l).par g₁
      rwa [hg₁e] at this
    have hc₁ : wcost Vtx.lam v (wrev (wend v l).par g₁) = wcost Vtx.lam (wend v l).par g₁ := by
      have := wcost_wrev lam_comm (wend v l).par g₁
      rwa [hg₁e] at this
    have hmeas : ((v.lev - (k + 1)) + ((wend v (wrev (wend v l).par g₁)).lev - (k + 1))).toNat < m := by
      rw [he₁, lev_par]; omega
    have hkw1 : k + 1 ≤ (wend v l).lev - 1 := by omega
    obtain ⟨g, hg, hge, hgc⟩ := ih _ hmeas v (wrev (wend v l).par g₁) rfl hkv (by rw [he₁, lev_par]; omega)
      (fun i hi1 hi2 => by
        rw [he₁] at hi2 ⊢
        rw [lev_par] at hi2
        have hi3 : i ≤ v.lev := hi2.trans (min_le_left _ _)
        have hi4 : i ≤ (wend v l).lev - 1 := hi2.trans (min_le_right _ _)
        rw [anc_par (k := i) (v := wend v l) hi4]
        exact hna i hi1 (le_min hi3 (by omega))) hr₁
    rw [he₁, anc_par (k := k + 1) (v := wend v l) hkw1] at hge
    exact ⟨g, hg, hge, by linarith⟩

omit hR₀ in
theorem first_link (hR₀ : 0 < R₀) (a : Vtx N) (l : List (Vtx N)) (hw : IsWalk Vtx.Link a l)
    (hne : wend a l ≠ a) : η ^ 2 * a.pi ≤ wcost Vtx.lam a l := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons b l ih =>
    simp only [wcost_cons]
    by_cases hb : b = a
    · subst hb
      rw [lam_self, zero_add]
      exact ih b hw.2 (by simpa using hne)
    · have h1 := eta2_pi_le_lam hP hR₀ hw.1 (Ne.symm hb)
      have h2 := wcost_nonneg (lam_nonneg hP hR₀) b l
      linarith

theorem last_link (a : Vtx N) (l : List (Vtx N)) (hw : IsWalk Vtx.Link a l) (hne : wend a l ≠ a) :
    η ^ 2 * (wend a l).pi ≤ wcost Vtx.lam a l := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons b l ih =>
    simp only [wcost_cons, wend_cons] at hne ⊢
    have h0 := lam_nonneg hP hR₀ a b
    by_cases hb : wend b l = b
    · have hab : a ≠ b := fun h => hne (by rw [hb, h])
      have h1 := eta2_pi_le_lam' hP hR₀ hw.1 hab
      have h2 := wcost_nonneg (lam_nonneg hP hR₀) b l
      rw [hb]
      linarith
    · have := ih b hw.2 hb
      linarith

theorem two_links (a : Vtx N) (l : List (Vtx N)) (hw : IsWalk Vtx.Link a l) (hnl : ¬a.Link (wend a l)) :
    η ^ 2 * a.pi + η ^ 2 * (wend a l).pi ≤ wcost Vtx.lam a l := by
  induction l generalizing a with
  | nil => exact absurd (adj_refl hP.alpha_pos hR₀ a).link hnl
  | cons b l ih =>
    simp only [wcost_cons, wend_cons] at hnl ⊢
    by_cases hb : b = a
    · subst hb
      rw [lam_self, zero_add]
      exact ih b hw.2 hnl
    · have h1 := eta2_pi_le_lam hP hR₀ hw.1 (Ne.symm hb)
      have hbe : wend b l ≠ b := fun h => hnl (by rw [h]; exact hw.1)
      have h2 := last_link hP hR₀ b l hw.2 hbe
      linarith

/-- **LB8** Every walk from `v` to `w ≠ v` has `λ`-cost `≥ η³ P(v, w)`. -/
theorem lower_lam (hL : D.IsLength) [ProperSpace D.Space] {v : Vtx N} {l : List (Vtx N)}
    (hw : IsWalk Vtx.Link v l) (hne : wend v l ≠ v) : η ^ 3 * v.P (wend v l) ≤ wcost Vtx.lam v l := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  obtain ⟨hkmin, hadj⟩ := kLev_spec hP hR₀ v (wend v l)
  have hPdef : v.P (wend v l) = max (v.anc (v.kLev (wend v l))).pi ((wend v l).anc (v.kLev (wend v l))).pi := rfl
  by_cases hkv : v.kLev (wend v l) = v.lev
  · have hav : v.anc (v.kLev (wend v l)) = v := by rw [hkv, anc_self]
    rw [hav] at hadj
    have h1 : η * v.P (wend v l) ≤ v.pi := by
      rw [hPdef, hav, mul_max_of_nonneg _ _ hη0.le]
      exact max_le (by nlinarith [pi_pos hP v]) (pi_adj hP hR₀ hadj)
    have h2 := first_link hP hR₀ v l hw hne
    calc η ^ 3 * v.P (wend v l) = η ^ 2 * (η * v.P (wend v l)) := by ring
      _ ≤ η ^ 2 * v.pi := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
      _ ≤ _ := h2
  by_cases hkw : v.kLev (wend v l) = (wend v l).lev
  · have haw : (wend v l).anc (v.kLev (wend v l)) = wend v l := by rw [hkw, anc_self]
    rw [haw] at hadj
    have h1 : η * v.P (wend v l) ≤ (wend v l).pi := by
      rw [hPdef, haw, mul_max_of_nonneg _ _ hη0.le]
      exact max_le (pi_adj hP hR₀ hadj.symm) (by nlinarith [pi_pos hP (wend v l)])
    have h2 := last_link hP hR₀ v l hw hne
    calc η ^ 3 * v.P (wend v l) = η ^ 2 * (η * v.P (wend v l)) := by ring
      _ ≤ η ^ 2 * (wend v l).pi := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
      _ ≤ _ := h2
  set k := v.kLev (wend v l) with hk
  have hkv' : k < v.lev := lt_of_le_of_ne (hkmin.trans (min_le_left _ _)) hkv
  have hkw' : k < (wend v l).lev := lt_of_le_of_ne (hkmin.trans (min_le_right _ _)) hkw
  have hna : ∀ i, k < i → i ≤ min v.lev (wend v l).lev → ¬(v.anc i).Adj ((wend v l).anc i) :=
    fun i hi1 hi2 h => by
      have := le_kLev hi2 h
      omega
  obtain ⟨g, hg, hge, hgc⟩ := reduce hP hR₀ hL k _ v l rfl hkv' hkw' hna hw
  have hl1 : (v.anc (k + 1)).lev = k + 1 := lev_anc (by omega)
  have hl2 : ((wend v l).anc (k + 1)).lev = k + 1 := lev_anc (by omega)
  have hnl : ¬(v.anc (k + 1)).Link ((wend v l).anc (k + 1)) := fun h =>
    hna (k + 1) (by omega) (by omega) (h.adj_of_lev_eq (by rw [hl1, hl2]))
  have h2 := two_links hP hR₀ (v.anc (k + 1)) g hg (by rw [hge]; exact hnl)
  rw [hge] at h2
  have hpv := eta_mul_pi_par_le hP (v.anc (k + 1))
  have hpw := eta_mul_pi_par_le hP ((wend v l).anc (k + 1))
  rw [par_anc (by omega)] at hpv hpw
  have hP' : v.P (wend v l) ≤ (v.anc k).pi + ((wend v l).anc k).pi := by
    rw [hPdef]
    exact max_le (by linarith [(pi_pos hP ((wend v l).anc k)).le]) (by linarith [(pi_pos hP (v.anc k)).le])
  calc η ^ 3 * v.P (wend v l) ≤ η ^ 3 * ((v.anc k).pi + ((wend v l).anc k).pi) :=
        mul_le_mul_of_nonneg_left hP' (by positivity)
    _ = η ^ 2 * (η * (v.anc k).pi) + η ^ 2 * (η * ((wend v l).anc k).pi) := by ring
    _ ≤ η ^ 2 * (v.anc (k + 1)).pi + η ^ 2 * ((wend v l).anc (k + 1)).pi :=
        add_le_add (mul_le_mul_of_nonneg_left hpv (sq_nonneg η)) (mul_le_mul_of_nonneg_left hpw (sq_nonneg η))
    _ ≤ wcost Vtx.lam (v.anc (k + 1)) g := h2
    _ ≤ wcost Vtx.lam v l := hgc

/-- **Lemma 8.3, lower bound**: `η⁷ P(v, w) ≤ d_G(v, w)` for distinct vertices. -/
theorem eta7_P_le_dG (hL : D.IsLength) [ProperSpace D.Space] {v w : Vtx N} (hvw : v ≠ w) :
    η ^ 7 * v.P w ≤ v.dG w := by
  refine le_dG hP hR₀ fun l hl he => ?_
  have h1 := lower_lam hP hR₀ hL hl (by rw [he]; exact Ne.symm hvw)
  rw [he] at h1
  have h2 : wcost (fun x y => η ^ 4 * Vtx.lam x y) v l ≤ wcost Vtx.ell v l :=
    wcost_le_wcost (fun x y h => eta4_lam_le_ell hP hR₀ h) hl
  rw [wcost_const_mul] at h2
  have hη0 := hP.eta_pos
  calc η ^ 7 * v.P w = η ^ 4 * (η ^ 3 * v.P w) := by ring
    _ ≤ η ^ 4 * wcost Vtx.lam v l := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h2

end Vtx

end ConformalDimension.Graph
