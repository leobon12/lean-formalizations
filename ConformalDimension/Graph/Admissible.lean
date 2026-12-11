import ConformalDimension.Graph.Chains

/-!
# Lemma 8.1: admissibility of the weights `σ` (blueprint A §A8.1; packet PA-2)

Standing hypotheses (SH): `D.IsLength`, `[ProperSpace D.Space]`; parameters (PA) (`ParamsA α ζ η`), `R₀ > 0`;
`R = r_{j−1}`, `r = r_j`, `u = u_j`. Chains `x_0, …, x_n` with consecutive overlapping `C_i = B_{4r}(x_i)`.

* `one_le_sum_sigmaW_of_levels` (the "Case N" engine of A8.CORE): for a `1`-Lipschitz level function `L` with the
  inner and outer path properties at levels `2u`, `4u`, if every chain point with `L(x_i) ∈ (2u − 4r, 4u + 4r)` has
  `e_{x_i}(a₀) ≥ u`, then `Σ σ ≥ 1` (trimming + A8.C0);
* **Lemma A8.CORE** (`one_le_sum_sigmaW_core`): abstract admissibility under (Pin)/(Pout); the swallowing case uses
  `F̃(x_k, j)` and the good band, and reduces to the engine with `L' = e_w − (t + u)`;
* **Lemma A8.PT** (`exists_escPath_joinLevel_le`): if `e_y(z) < c'`, some escape path from `y` keeps `g^z_y ≤ c'`;
* **Lemma 8.1** (`admissible_chain`): if `B_{4r}(x_0) ∩ B_R(y) ≠ ∅` and `B_{4r}(x_n) ⊄ B_{2R}(y)` then
  `Σ_{i=0}^n σ(x_i, j) ≥ 1`. Case 1 (`e_y(z) ≥ 3R/2`): A8.CORE with `L = e_y − R`, `a₀ = y`; case 2: A8.CORE for the
  reversed chain with `L = 2R − g^z_y`, `a₀ = z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d}

/-- A function that is `1`-Lipschitz for `D` is continuous (for the Euclidean topology). -/
theorem continuous_of_abs_sub_le {L : Rd d → ℝ} (hLip : ∀ p q, |L p - L q| ≤ D.1 (p, q)) : Continuous L := by
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_metric_lt D p hε] with q hq
  rw [Real.dist_eq]
  calc |L q - L p| ≤ D.1 (q, p) := hLip q p
    _ = D.1 (p, q) := D.apply_comm q p
    _ < ε := hq

/-- The "Case N" engine of **A8.CORE**. Let `L` be `1`-Lipschitz for `D` and `a₀ ∈ E` with
(Pin) every `p` with `L(p) ≤ 2u` is joined to `a₀` by paths on which `L ≤ 2u + ε` (every `ε > 0`), and
(Pout) for `q` with `L(q) ≥ 4u` and compact `K` with `L ≤ c` on `K`, `0 ≤ c < 4u`, some escape path from `q` avoids
`K`.
For a chain with `C_0 ∩ {L ≤ 2u} ≠ ∅`, `C_n ∩ {L ≥ 4u} ≠ ∅` and all `σ(x_i, j) < 1`: if every `x_i` with
`L(x_i) ∈ (2u − 4r, 4u + 4r)` has `e_{x_i}(a₀) ≥ u`, then `Σ_{i=0}^n σ(x_i, j) ≥ 1`. -/
theorem one_le_sum_sigmaW_of_levels (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] {α ζ R₀ : ℝ} {j : ℤ}
    (hr : 0 < rScale α R₀ j) (hru : 8 * rScale α R₀ j < uScale α ζ R₀ j)
    {L : Rd d → ℝ} (hLip : ∀ p q, |L p - L q| ≤ D.1 (p, q)) {a₀ : Rd d}
    (hPin : ∀ p, L p ≤ 2 * uScale α ζ R₀ j → ∀ ε > 0, ∃ (π : ℝ → Rd d) (T : ℝ), 0 ≤ T ∧
      ContinuousOn π (Icc 0 T) ∧ π 0 = p ∧ π T = a₀ ∧ ∀ s ∈ Icc 0 T, L (π s) ≤ 2 * uScale α ζ R₀ j + ε)
    (hPout : ∀ q, 4 * uScale α ζ R₀ j ≤ L q → ∀ (K : Set (Rd d)) (c : ℝ), IsCompact K → 0 ≤ c → (∀ k ∈ K, L k ≤ c) →
      c < 4 * uScale α ζ R₀ j → ∃ γ ∈ escPaths (cocompact (Rd d)) q, ∀ t, 0 ≤ t → γ t ∉ K)
    {x : ℕ → Rd d} {n : ℕ} (hov : ChainOverlap D (4 * rScale α R₀ j) x n)
    (h0 : ∃ p, D.1 (x 0, p) < 4 * rScale α R₀ j ∧ L p ≤ 2 * uScale α ζ R₀ j)
    (hn : ∃ q, D.1 (x n, q) < 4 * rScale α R₀ j ∧ 4 * uScale α ζ R₀ j ≤ L q)
    (hσ : ∀ i ≤ n, sigmaW D α ζ R₀ j (x i) < 1)
    (hgood : ∀ i ≤ n, 2 * uScale α ζ R₀ j - 4 * rScale α R₀ j < L (x i) →
      L (x i) < 4 * uScale α ζ R₀ j + 4 * rScale α R₀ j →
      uScale α ζ R₀ j ≤ escLevel D (cocompact (Rd d)) (x i) a₀) :
    1 ≤ ∑ i ∈ Finset.range (n + 1), sigmaW D α ζ R₀ j (x i) := by
  set r := rScale α R₀ j with hrdef
  set u := uScale α ζ R₀ j with hudef
  have hu : 0 < u := by linarith
  have hLc : Continuous L := continuous_of_abs_sub_le hLip
  obtain ⟨a, b, hab2, hbn, ⟨p, hp, hpL⟩, ⟨q, hq, hqL⟩, -, hbnd⟩ :=
    exists_trim hLip hr (lo := 2 * u) (hi := 4 * u) (by linarith) hov h0 hn
  have hab : a ≤ b := by omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc a b) ?_
    fun i _ _ => sigmaW_nonneg (x i))
  swap
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  refine one_le_sum_sigmaW_of_escape hd hL hr hu hab (fun i h1 h2 => hov i (by omega))
    (fun i h1 h2 => hσ i (by omega)) ?_
  intro i hai hib
  obtain ⟨hbl, hbu⟩ := hbnd i hai hib
  have hga := hgood i (by omega) hbl hbu
  have hxK : ∀ u' : ℝ, 0 ≤ u' → x i ∈ {y | D.1 (x i, y) ≤ u'} := fun u' hu' => by
    show D.1 (x i, x i) ≤ u'
    rw [D.apply_self]
    exact hu'
  by_cases hout : ∀ y, D.1 (x i, y) < u → L y < 4 * u
  · -- the ball `B_u(x_i)` misses `{L ≥ 4u}`: escape from `q ∈ C_b` around `B̄_{u'}(x_i)`
    refine ⟨q, ⟨b, hab, le_rfl, hq⟩, ?_⟩
    refine le_of_forall_nonneg_lt_le (escLevel_nonneg D _ _ _) fun u' hu'0 hu'u => ?_
    have hKc : IsCompact {y | D.1 (x i, y) ≤ u'} := isCompact_closedBallD D (x i) u'
    obtain ⟨k₀, hk₀K, hk₀max⟩ := hKc.exists_isMaxOn ⟨x i, hxK u' hu'0⟩ hLc.continuousOn
    have hk₀K' : D.1 (x i, k₀) ≤ u' := hk₀K
    have hc4 : L k₀ < 4 * u := hout k₀ (lt_of_le_of_lt hk₀K' hu'u)
    have hxk : L (x i) ≤ L k₀ := hk₀max (hxK u' hu'0)
    obtain ⟨γ, hγ, hav⟩ := hPout q hqL {y | D.1 (x i, y) ≤ u'} (L k₀) hKc (by linarith)
      (fun k hk => hk₀max hk) hc4
    have hlev : u' ≤ lev D (x i) γ := le_lev D fun t ht => by
      have h := hav t ht
      simp only [mem_ofPred_eq, not_le] at h
      exact h.le
    exact hlev.trans (lev_le_escLevel D hγ)
  · -- the ball `B_u(x_i)` misses `{L ≤ 2u}`: join `p ∈ C_a` to `a₀` around `B̄_{u'}(x_i)`
    push Not at hout
    obtain ⟨y₀, hy₀, hy₀L⟩ := hout
    have hin : ∀ y, D.1 (x i, y) < u → 2 * u < L y := by
      intro y hy
      have h1 := (abs_le.1 (hLip y₀ y)).2
      have h2 := D.apply_triangle y₀ (x i) y
      rw [D.apply_comm y₀ (x i)] at h2
      linarith
    refine ⟨p, ⟨a, le_rfl, hab, hp⟩, ?_⟩
    refine le_of_forall_nonneg_lt_le (escLevel_nonneg D _ _ _) fun u' hu'0 hu'u => ?_
    have hKc : IsCompact {y | D.1 (x i, y) ≤ u'} := isCompact_closedBallD D (x i) u'
    obtain ⟨k₁, hk₁K, hk₁min⟩ := hKc.exists_isMinOn ⟨x i, hxK u' hu'0⟩ hLc.continuousOn
    have hk₁K' : D.1 (x i, k₁) ≤ u' := hk₁K
    have hm : 2 * u < L k₁ := hin k₁ (lt_of_le_of_lt hk₁K' hu'u)
    obtain ⟨π, T, hT, hπc, hπ0, hπT, hπL⟩ := hPin p hpL ((L k₁ - 2 * u) / 2) (by linarith)
    have hπK : ∀ s ∈ Icc 0 T, u' ≤ D.1 (x i, π s) := by
      intro s hs
      by_contra hlt
      push Not at hlt
      have h1 : L k₁ ≤ L (π s) := hk₁min (show D.1 (x i, π s) ≤ u' from hlt.le)
      have h2 := hπL s hs
      linarith
    have h := min_le_escLevel_of_continuousOn D (cocompact (Rd d)) (x i) hT hπc hπK
    rw [hπ0, hπT, min_eq_left (hu'u.le.trans hga)] at h
    exact h

/-- **Lemma A8.CORE (abstract admissibility).** Assume (PA), `R₀ > 0`. Let `L` be `1`-Lipschitz for `D`, `a₀ ∈ E`, with
(Pin) for every `p` and `ε > 0` a path from `p` to `a₀` on which `L ≤ max(L(p), 0) + ε`;
(Pout) for every `q`, compact `K` and `c ≥ 0` with `L ≤ c` on `K`, `c < L(q)` and `c < R/2`, an escape path from `q`
avoiding `K` (the blueprint's `sup_K L < min(L(q), R/2)` with an explicit level `c`). If `C_0 ∩ {L ≤ 0} ≠ ∅` and `C_n ∩ {L ≥ R/2} ≠ ∅` then `Σ_{i=0}^n σ(x_i, j) ≥ 1`. -/
theorem one_le_sum_sigmaW_core (hL : D.IsLength) [ProperSpace D.Space] {α ζ η R₀ : ℝ} (hP : ParamsA α ζ η)
    (hR₀ : 0 < R₀) {j : ℤ} {L : Rd d → ℝ} (hLip : ∀ p q, |L p - L q| ≤ D.1 (p, q)) {a₀ : Rd d}
    (hPin : ∀ p, ∀ ε > 0, ∃ (π : ℝ → Rd d) (T : ℝ), 0 ≤ T ∧ ContinuousOn π (Icc 0 T) ∧ π 0 = p ∧ π T = a₀ ∧
      ∀ s ∈ Icc 0 T, L (π s) ≤ max (L p) 0 + ε)
    (hPout : ∀ q (K : Set (Rd d)) (c : ℝ), IsCompact K → 0 ≤ c → (∀ k ∈ K, L k ≤ c) → c < L q →
      c < rScale α R₀ (j - 1) / 2 → ∃ γ ∈ escPaths (cocompact (Rd d)) q, ∀ t, 0 ≤ t → γ t ∉ K)
    {x : ℕ → Rd d} {n : ℕ} (hov : ChainOverlap D (4 * rScale α R₀ j) x n)
    (h0 : ∃ p, D.1 (x 0, p) < 4 * rScale α R₀ j ∧ L p ≤ 0)
    (hn : ∃ q, D.1 (x n, q) < 4 * rScale α R₀ j ∧ rScale α R₀ (j - 1) / 2 ≤ L q) :
    1 ≤ ∑ i ∈ Finset.range (n + 1), sigmaW D α ζ R₀ j (x i) := by
  set r := rScale α R₀ j with hrdef
  set u := uScale α ζ R₀ j with hudef
  set R := rScale α R₀ (j - 1) with hRdef
  have hr : 0 < r := hP.r_pos hR₀ j
  have hu : 0 < u := hP.u_pos hR₀ j
  have hR : 0 < R := hP.r_pos hR₀ (j - 1)
  have h64 : 64 * r < u := hP.r64_lt_u hR₀ j
  have huR : u ≤ R / 128 := hP.u_le hR₀.le j
  have hsum : 4 * u + 4 * r + 5 * R / 16 < R / 2 := hP.sum_lt hR₀ j
  obtain ⟨p₀, hp₀, hp₀L⟩ := h0
  obtain ⟨q₀, hq₀, hq₀L⟩ := hn
  have hd : 0 < d := pos_of_ne (x := p₀) (y := q₀) fun h => by rw [h] at hp₀L; linarith
  -- if some `σ = 1` there is nothing to prove
  by_cases hσ : ∀ i ≤ n, sigmaW D α ζ R₀ j (x i) < 1
  swap
  · push Not at hσ
    obtain ⟨i, hi, h1⟩ := hσ
    exact h1.trans (Finset.single_le_sum (fun k _ => sigmaW_nonneg (x k)) (Finset.mem_range.2 (by omega)))
  by_cases hN : ∀ i ≤ n, 2 * u - 4 * r < L (x i) → L (x i) < 4 * u + 4 * r →
      u ≤ escLevel D (cocompact (Rd d)) (x i) a₀
  · -- Case N
    refine one_le_sum_sigmaW_of_levels hd hL hr (by linarith) hLip ?_ ?_ hov ⟨p₀, hp₀, by linarith⟩
      ⟨q₀, hq₀, by linarith⟩ hσ hN
    · intro p hp ε hε
      obtain ⟨π, T, hT, hπc, hπ0, hπT, hπL⟩ := hPin p ε hε
      have hmax : max (L p) 0 ≤ 2 * u := max_le hp (by linarith)
      exact ⟨π, T, hT, hπc, hπ0, hπT, fun s hs => (hπL s hs).trans (by linarith)⟩
    · intro q hq K c hKc hc hK hc4
      exact hPout q K c hKc hc hK (by linarith) (by linarith)
  -- Case S: some `x_k` with `L(x_k) ∈ (2u − 4r, 4u + 4r)` and `e_{x_k}(a₀) < u`
  push Not at hN
  obtain ⟨k, hk, hk1, hk2, hk3⟩ := hN
  -- (S1) `e_{x_k}(p₀) < u`
  have hS1 : escLevel D (cocompact (Rd d)) (x k) p₀ < u := by
    obtain ⟨π, T, hT, hπc, hπ0, hπT, hπL⟩ := hPin p₀ ((u - 4 * r) / 2) (by linarith)
    have hfar : ∀ s ∈ Icc 0 T, u ≤ D.1 (x k, π (T - s)) := by
      intro s hs
      by_contra hlt
      push Not at hlt
      have h1 := (abs_le.1 (hLip (x k) (π (T - s)))).2
      have h2 := hπL (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [max_eq_right hp₀L] at h2
      linarith
    have hc : ContinuousOn (fun s => π (T - s)) (Icc 0 T) :=
      hπc.comp (continuousOn_const.sub continuousOn_id) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := min_le_escLevel_of_continuousOn D (cocompact (Rd d)) (x k) hT hc hfar
    simp only [sub_zero, sub_self, hπ0, hπT] at h
    by_contra hge
    push Not at hge
    rw [min_eq_left hge] at h
    linarith
  -- (S2) `e_{x_k}(q₀) ≥ 5R/16`
  have hS2 : 5 * R / 16 ≤ escLevel D (cocompact (Rd d)) (x k) q₀ := by
    refine le_of_forall_nonneg_lt_le (escLevel_nonneg D _ _ _) fun ρ hρ0 hρ => ?_
    obtain ⟨γ, hγ, hav⟩ := hPout q₀ {y | D.1 (x k, y) ≤ ρ} (L (x k) + ρ) (isCompact_closedBallD D (x k) ρ)
      (by linarith)
      (fun y hy => by
        have h1 := (abs_le.1 (hLip y (x k))).2
        have h2 : D.1 (x k, y) ≤ ρ := hy
        rw [D.apply_comm] at h1
        linarith) (by linarith) (by linarith)
    have hlev : ρ ≤ lev D (x k) γ := le_lev D fun t ht => by
      have h := hav t ht
      simp only [mem_ofPred_eq, not_le] at h
      exact h.le
    exact hlev.trans (lev_le_escLevel D hγ)
  -- `σ(x_k, j) < 1` gives `F̃(x_k, j)`
  obtain ⟨w, t, ht, hgoodB, hsub1, hsub2⟩ := fTilde_of_sigmaW_lt_one (hσ k hk)
  have hp₀w : escLevel D (cocompact (Rd d)) w p₀ ≤ t :=
    hsub1 (show escLevel D (cocompact (Rd d)) (x k) p₀ < R / 16 by linarith)
  have hq₀w : t + 8 * u ≤ escLevel D (cocompact (Rd d)) w q₀ := by
    by_contra hlt
    push Not at hlt
    have h := hsub2 (show escLevel D (cocompact (Rd d)) w q₀ < t + 8 * u from hlt)
    have h' : escLevel D (cocompact (Rd d)) (x k) q₀ < 5 * R / 16 := h
    linarith
  -- the engine for `L' = e_w − (t + u)`, `a₀' = w`
  refine one_le_sum_sigmaW_of_levels hd hL hr (by linarith)
    (L := fun p => escLevel D (cocompact (Rd d)) w p - (t + u)) (a₀ := w) ?_ ?_ ?_ hov ⟨p₀, hp₀, ?_⟩
    ⟨q₀, hq₀, ?_⟩ hσ ?_
  · intro p q
    simp only [sub_sub_sub_cancel_right]
    exact abs_escLevel_sub_le hL _ w p q
  · intro p hp ε hε
    obtain ⟨P, hP0, hP1, -, -, hdesc⟩ := exists_geodesicMap_descent hL p w
    refine ⟨P, D.1 (p, w), D.nonneg p w, P.continuous.continuousOn, hP0, hP1, fun s hs => ?_⟩
    have h := hdesc (cocompact (Rd d)) s hs
    linarith
  · intro q hq K c _ hc hK hc4
    exact exists_escPath_avoiding (c := c + (t + u)) (by linarith) (fun k hk => by linarith [hK k hk])
      (by linarith)
  · linarith
  · linarith
  · intro i hi h1 h2
    exact hgoodB (x i) (by linarith) (by linarith)

/-- **Lemma A8.PT (case-2 escape).** If `e_y(z) < c'` then some escape path `γ` from `y` has `g^z_y ≤ c'` along `γ`
(`g^z_y = escLevel D (𝓝 z) y`, the joining level of `z`). -/
theorem exists_escPath_joinLevel_le (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] {y z : Rd d} {c' : ℝ}
    (hc : escLevel D (cocompact (Rd d)) y z < c') :
    ∃ γ ∈ escPaths (cocompact (Rd d)) y, ∀ t, 0 ≤ t → escLevel D (𝓝 z) y (γ t) ≤ c' := by
  set c := escLevel D (cocompact (Rd d)) y z with hcdef
  have hc0 : 0 ≤ c := escLevel_nonneg D _ y z
  set ρ := (c + c') / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨o, ho⟩ := hullSphere_nonempty (D := D) hd hL y hρ0
  obtain ⟨P, hP0, hPρ, hPs⟩ := exists_geodesic_to_hullSphere hL ho
  have heo : escLevel D (cocompact (Rd d)) y o = ρ := ho.1
  obtain ⟨Γ, hΓ, hΓlev⟩ := exists_lev_gt D (F := cocompact (Rd d)) (y := y) (p := o) (c := (c + ρ) / 2)
    (by linarith) (by rw [heo]; linarith)
  -- along `Γ` the joining level stays `≤ c'`
  have hΓg : ∀ t, 0 ≤ t → escLevel D (𝓝 z) y (Γ t) ≤ c' := by
    intro t ht
    by_contra hgt
    push Not at hgt
    obtain ⟨γ', hγ', hγ'lev⟩ := exists_lev_gt D (F := 𝓝 z) (y := y) (p := Γ t) (c := c') (by linarith) hgt
    obtain ⟨π, hπc, hπ0, hπ1, hπγ⟩ := exists_unit_reparam hγ'
    have hDz : c' ≤ D.1 (y, z) := by
      have hlim : Tendsto (fun s => D.1 (y, γ' s)) atTop (𝓝 (D.1 (y, z))) :=
        ((continuous_metric_left D y).tendsto z).comp hγ'.2
      exact ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun s hs => (hγ'lev.trans_le (lev_le D hs)).le⟩)
    have hπD : ∀ s ∈ Icc (0 : ℝ) 1, c < D.1 (y, π s) := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1, hπ1]
        linarith
      · obtain ⟨t', ht', hπt'⟩ := hπγ s ⟨hs.1, h1⟩
        rw [hπt']
        have := lev_le D (y := y) (γ := γ') ht'
        linarith
    have hE10 := escLevel_eq_on_Icc hL (F := cocompact (Rd d)) (y := y) zero_le_one hπc
      (by rw [hπ1]) hπD 0 ⟨le_rfl, zero_le_one⟩
    rw [hπ0] at hE10
    have := lev_le_escLevel_apply D (y := y) hΓ ht
    linarith
  -- prepend the geodesic from `y` to `o`
  have hPa : P ρ = Γ 0 := by rw [hPρ, hΓ.1]
  refine ⟨prepend P Γ ρ hPa, ?_, fun t ht => ?_⟩
  · have h := prepend_mem_escPaths P Γ hρ0.le hPa (by rw [hPρ]; exact hΓ)
    rwa [hP0] at h
  · rcases le_or_gt t ρ with h | h
    · rw [prepend_apply_of_le P Γ hPa h]
      have h1 := escLevel_le_metric D (𝓝 z) y (P t)
      rw [(hPs t ⟨ht, h⟩).1] at h1
      linarith
    · rw [prepend_apply_of_lt P Γ hPa h]
      exact hΓg (t - ρ) (by linarith)

/-- **Lemma 8.1 (admissibility; pdf p. 23).** Assume (SH), (PA) and `R₀ > 0`; let `j ∈ ℤ`, `y ∈ E` and `x_0, …, x_n`
with consecutive overlapping `B_{4r_j}(x_i)`, `B_{4r_j}(x_0) ∩ B_{r_{j−1}}(y) ≠ ∅` and
`B_{4r_j}(x_n) ⊄ B_{2r_{j−1}}(y)`. Then `Σ_{i=0}^n σ(x_i, j) ≥ 1`. (The paper's case is `R₀ = 1`.) -/
theorem admissible_chain (hL : D.IsLength) [ProperSpace D.Space] {α ζ η R₀ : ℝ} (hP : ParamsA α ζ η)
    (hR₀ : 0 < R₀) (j : ℤ) (y : Rd d) (x : ℕ → Rd d) (n : ℕ) (hov : ChainOverlap D (4 * rScale α R₀ j) x n)
    (h0 : ({p | D.1 (x 0, p) < 4 * rScale α R₀ j} ∩ {p | D.1 (y, p) < rScale α R₀ (j - 1)}).Nonempty)
    (hn : ¬{z | D.1 (x n, z) < 4 * rScale α R₀ j} ⊆ {z | D.1 (y, z) < 2 * rScale α R₀ (j - 1)}) :
    1 ≤ ∑ i ∈ Finset.range (n + 1), sigmaW D α ζ R₀ j (x i) := by
  set r := rScale α R₀ j with hrdef
  set R := rScale α R₀ (j - 1) with hRdef
  have hR : 0 < R := hP.r_pos hR₀ _
  obtain ⟨p₀, hp₀x, hp₀y⟩ := h0
  obtain ⟨z, hzx, hzy⟩ := not_subset.1 hn
  have hp₀x' : D.1 (x 0, p₀) < 4 * r := hp₀x
  have hp₀y' : D.1 (y, p₀) < R := hp₀y
  have hzx' : D.1 (x n, z) < 4 * r := hzx
  have hzy' : 2 * R ≤ D.1 (y, z) := not_lt.1 hzy
  have hzne : z ≠ y := fun h => by rw [h, D.apply_self] at hzy'; linarith
  have hd : 0 < d := pos_of_ne hzne
  by_cases hcase : 3 * R / 2 ≤ escLevel D (cocompact (Rd d)) y z
  · -- Case 1: `L = e_y − R`, `a₀ = y`
    refine one_le_sum_sigmaW_core hL hP hR₀ (L := fun p => escLevel D (cocompact (Rd d)) y p - R) (a₀ := y)
      ?_ ?_ ?_ hov ⟨p₀, hp₀x', ?_⟩ ⟨z, hzx', ?_⟩
    · intro p q
      simp only [sub_sub_sub_cancel_right]
      exact abs_escLevel_sub_le hL _ y p q
    · intro p ε hε
      obtain ⟨P, hP0, hP1, -, -, hdesc⟩ := exists_geodesicMap_descent hL p y
      refine ⟨P, D.1 (p, y), D.nonneg p y, P.continuous.continuousOn, hP0, hP1, fun s hs => ?_⟩
      have h1 := hdesc (cocompact (Rd d)) s hs
      have h2 := le_max_left (escLevel D (cocompact (Rd d)) y p - R) 0
      linarith
    · intro q K c _ hc hK hcq hcR
      exact exists_escPath_avoiding (c := c + R) (by linarith) (fun k hk => by linarith [hK k hk])
        (by linarith)
    · have := escLevel_le_metric D (cocompact (Rd d)) y p₀
      linarith
    · linarith
  · -- Case 2: the reversed chain, `L = 2R − g^z_y`, `a₀ = z`
    push Not at hcase
    have hsum := one_le_sum_sigmaW_core hL hP hR₀ (L := fun p => 2 * R - escLevel D (𝓝 z) y p) (a₀ := z)
      (x := fun i => x (n - i)) (n := n) ?_ ?_ ?_ hov.reverse ⟨z, by simpa using hzx', ?_⟩
      ⟨p₀, by simpa using hp₀x', ?_⟩
    · have h := Finset.sum_range_reflect (fun i => sigmaW D α ζ R₀ j (x i)) (n + 1)
      simp only [add_tsub_cancel_right] at h
      rw [← h]
      exact hsum
    · intro p q
      rw [show 2 * R - escLevel D (𝓝 z) y p - (2 * R - escLevel D (𝓝 z) y q) =
        escLevel D (𝓝 z) y q - escLevel D (𝓝 z) y p by ring, D.apply_comm]
      exact abs_escLevel_sub_le hL _ y q p
    · intro p ε hε
      have hγex : ∃ γ ∈ escPaths (𝓝 z) p, ∀ t, 0 ≤ t → escLevel D (𝓝 z) y p - ε < escLevel D (𝓝 z) y (γ t) := by
        rcases le_or_gt ε (escLevel D (𝓝 z) y p) with hle | hlt
        · obtain ⟨γ, hγ, hlev⟩ := exists_lev_gt D (F := 𝓝 z) (y := y) (p := p)
            (c := escLevel D (𝓝 z) y p - ε) (by linarith) (by linarith)
          exact ⟨γ, hγ, fun t ht => hlev.trans_le (lev_le_escLevel_apply D hγ ht)⟩
        · obtain ⟨γ, hγ⟩ := escPaths_nhds_nonempty p z
          exact ⟨γ, hγ, fun t _ => by have := escLevel_nonneg D (𝓝 z) y (γ t); linarith⟩
      obtain ⟨γ, hγ, hγg⟩ := hγex
      obtain ⟨π, hπc, hπ0, hπ1, hπγ⟩ := exists_unit_reparam hγ
      refine ⟨π, 1, zero_le_one, hπc, hπ0, hπ1, fun s hs => ?_⟩
      have hm := le_max_left (2 * R - escLevel D (𝓝 z) y p) 0
      have hm' := le_max_right (2 * R - escLevel D (𝓝 z) y p) 0
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1, hπ1, escLevel_nhds_self D y z]
        linarith
      · obtain ⟨t, ht, hπt⟩ := hπγ s ⟨hs.1, h1⟩
        rw [hπt]
        have := hγg t ht
        linarith
    · intro q K c _ hc hK hcq hcR
      obtain ⟨P, hP0, hP1, -, -, hdesc⟩ := exists_geodesicMap_descent hL q y
      obtain ⟨γ, hγ, hγg⟩ := exists_escPath_joinLevel_le hd hL (c' := 3 * R / 2) hcase
      have hPa : P (D.1 (q, y)) = γ 0 := by rw [hP1, hγ.1]
      refine ⟨prepend P γ (D.1 (q, y)) hPa, ?_, fun t ht hK' => ?_⟩
      · have h := prepend_mem_escPaths P γ (D.nonneg q y) hPa (by rw [hP1]; exact hγ)
        rwa [hP0] at h
      · rcases le_or_gt t (D.1 (q, y)) with h | h
        · rw [prepend_apply_of_le P γ hPa h] at hK'
          have h1 := hK _ hK'
          have h2 := hdesc (𝓝 z) t ⟨ht, h⟩
          linarith
        · rw [prepend_apply_of_lt P γ hPa h] at hK'
          have h1 := hK _ hK'
          have h2 := hγg (t - D.1 (q, y)) (by linarith)
          linarith
    · rw [escLevel_nhds_self D y z]
      linarith
    · have := escLevel_le_metric D (𝓝 z) y p₀
      linarith

end ConformalDimension.Graph
