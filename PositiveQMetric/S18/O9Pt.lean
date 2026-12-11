import PositiveQMetric.S18.O9Nu

/-!
# O9-Pt: Lemma 13.14 "at every point" for the label lattice (QAUDIT-9 §K″2 item 5b) — BLOCKED (reduction proved)

`T18F4O9PtC7` asks that, with probability `≥ 1 − pUp/192`, every point `x` of `K_{0,R}` has at most
`1/32` of the window's levels `j` with a level-`(j+1)` lattice site `g` within `64^j` of `x` lacking
the chain envelope `t18ChainEnv … g (t18MesoLevel R (c7Nν ε ν)) (j + 1)`. Each such envelope is the
chain **concentric at its own site `g`**, and the site changes with the level.

What is proved here (no open input):

* `o9pt_chainPtEvent_anti`: the per-point event shrinks as the depth grows (O9-Nu's monotonicity
  `o9nu_chainEnv_mono_top`), so the mesoscopic depth `c7Nν ε ν` reduces to the fixed depth `d + 1`.
* `o9pt_bad_subset`: a point `x` within `ε²R` of a point `y` has its bad levels among `y`'s bad levels
  at the doubled radius `2·64^j` (deterministic; `ε²R ≤ 64^j` on the window).
* `o9pt_union`: the union over one representative point of `K_{0,R}` per cell of the grid of mesh
  `ε²R/2` (at most `21^d ε^{−2d}` points): a per-point bound at rate `2d log 64 + 1` gives the
  probability bound `pUp/192` (the arithmetic of `o15ex_chainBound_of_perCentre`).
* **`o9pt_holds : O9PtPointInput p → T18F4O9PtC7 p`**.

What is **not** proved: the named hypothesis `O9PtPointInput`, the per-point bound at one point `y`
of `K_{0,R}` (depth `d + 1`, sites within `2·64^j`, rate `2d log 64 + 1`). It is the per-point analogue
of `o15ex_perCentre`, and it is not given by it: at a fixed `y` the level-`j` event concerns chains
centred at the level-`(j+1)` sites near `y`, a different centre at each level, while Lemma 13.14's
density argument (`C_k ≤ Z_k + (C_{k−1} − a)₊`, S15's `capped_envelope_chain_density_intrinsic_of_cap`)
runs along one concentric chain, and the annular core excess is not monotone in the centre. Points
of `K_{0,R}` near its boundary are a second, separate gap: their chains are clipped by the constraint,
which no chain data covers (the paper treats only chains with clearance). Report:
`planning/reports/O9-Pt.md`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## The depth reduction -/

/-- **The per-point event shrinks as the depth grows** (as `o9nu_exChainD_anti`): for `N₁ ≤ N`, a
level bad at depth `N` is bad at depth `N₁`, since the envelope at the higher top `t18MesoLevel R N₁`
gives it at the lower top `t18MesoLevel R N` (`o9nu_chainEnv_mono_top`). -/
theorem o9pt_chainPtEvent_anti {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) {N₁ N : ℕ}
    (hN : N₁ ≤ N) (mesh : ℤ → ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    c7r2ChainPtEvent p D c εc AH N mesh ε R ⊆ c7r2ChainPtEvent p D c εc AH N₁ mesh ε R := by
  intro h hh hgood
  apply hh
  intro x hx
  refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (hgood x hx)
  intro j ⟨hj, hbad⟩
  exact ⟨hj, fun H => hbad fun k hk => o9nu_chainEnv_mono_top D c εc AH R h _ (j + 1)
    (o9nu_mesoLevel_anti R hN) (H k hk)⟩

/-! ## The per-point failure at one point, and the named hypothesis -/

/-- **The per-point failure at one point `y`**: more than `1/32` of the window's levels `j` have a
level-`(j+1)` lattice site within `2·64^j` of `y` lacking the envelope at depth `N`. -/
def o9ptPointBad (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ) (N : ℕ) (mesh : ℤ → ℝ)
    (ε R : ℝ) (y : Space p.d) : Set (Distribution p.d) :=
  {h | ¬ 32 * {j ∈ scaleWin ε R | ¬ ∀ k : Fin p.d → ℤ,
      cubicalRadius (y - gridPoint (mesh (j + 1)) k) < 2 * (64 : ℝ) ^ j →
        t18ChainEnv p D c εc AHc R h (gridPoint (mesh (j + 1)) k) (t18MesoLevel R N) (j + 1)}.ncard ≤
    (scaleWin ε R).ncard}

/-- **The named hypothesis (open; not produced by any current item)**: Lemma 13.14 at one point of
`K_{0,R}` along the level-dependent label sites. At `D`'s own profile, with the quantifier order of
`T18F4O9PtC7` and `o15ex_perCentre`: `εc₀` first, `AHc` from `εc`, then for each admissible label
lattice a constant `Cc` such that at every point `y ∈ K_{0,R}` the per-point failure at the fixed depth
`d + 1` (sites within `2·64^j`) has probability `≤ Cc e^{−(2d log 64 + 1)|Win(ε,R)|}` for `ε < 1/64`.
It is the per-point analogue of `o15ex_perCentre` (whose events are concentric at one centre); it is
not implied by it (see the module docstring and the report). -/
def O9PtPointInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ cD : ℝ → ℝ,
    I11RescalingProfile p D cD → ∀ κ : ℝ, 1 ≤ κ →
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ mesh : ℤ → ℝ,
        (∀ j : ℤ, 0 < mesh (j + 1) ∧ mesh (j + 1) ≤ (64 : ℝ) ^ j ∧ (64 : ℝ) ^ j ≤ κ * mesh (j + 1)) →
        ∃ Cc : ℝ, ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
          ∀ y ∈ cappedConstraint (0 : Space p.d) R,
            i11Law p (o9ptPointBad p D cD εc AHc (p.d + 1) mesh ε R y) ≤
              ENNReal.ofReal (Cc * Real.exp (-(2 * p.d * Real.log 64 + 1) * (scaleWin ε R).ncard))

/-! ## From one point to all points of `K_{0,R}` -/

/-- **Nearby points** (deterministic): if `|y − x|_∞ < ε²R` and `y` is good (not in
`o9ptPointBad`), then `x` has at most `1/32` of the window's levels with a bad site within `64^j`
(on the window `ε²R ≤ 64^j`, so `64^j`-neighbours of `x` are `2·64^j`-neighbours of `y`). -/
theorem o9pt_bad_subset {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ) (N : ℕ)
    (mesh : ℤ → ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {x y : Space p.d}
    (hxy : cubicalRadius (y - x) < ε ^ 2 * R) (h : Distribution p.d)
    (hgood : h ∉ o9ptPointBad p D c εc AHc N mesh ε R y) :
    32 * {j ∈ scaleWin ε R | ¬ ∀ k : Fin p.d → ℤ,
      cubicalRadius (x - gridPoint (mesh (j + 1)) k) < (64 : ℝ) ^ j →
        t18ChainEnv p D c εc AHc R h (gridPoint (mesh (j + 1)) k) (t18MesoLevel R N) (j + 1)}.ncard ≤
      (scaleWin ε R).ncard := by
  have hg : 32 * {j ∈ scaleWin ε R | ¬ ∀ k : Fin p.d → ℤ,
      cubicalRadius (y - gridPoint (mesh (j + 1)) k) < 2 * (64 : ℝ) ^ j →
        t18ChainEnv p D c εc AHc R h (gridPoint (mesh (j + 1)) k) (t18MesoLevel R N) (j + 1)}.ncard ≤
      (scaleWin ε R).ncard := by
    by_contra hc
    exact hgood hc
  refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) hg
  intro j ⟨hj, hbad⟩
  refine ⟨hj, fun H => hbad fun k hk => H k ?_⟩
  have h1 := cubicalRadius_sub_le y x (gridPoint (mesh (j + 1)) k)
  have h2 : ε ^ 2 * R ≤ (64 : ℝ) ^ j := hj.1
  linarith

open Classical in
/-- **The union over the points of `K_{0,R}`** (as `o15ex_chainBound_of_perCentre`): a per-point
bound at every point of `K_{0,R}`, at rate `2d log 64 + 1`, gives the per-point event's probability
bound `pUp/192` for small `ε`. One representative point of `K_{0,R}` per cell of the grid of mesh
`u = ε²R/2` (at most `(16/ε² + 5)^d ≤ 21^d ε^{−2d}` of them) is within `u < ε²R` of every point of
its cell (`o9pt_bad_subset`). -/
theorem o9pt_union {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ) (N : ℕ)
    (mesh : ℤ → ℝ) (Cc : ℝ)
    (hpt : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
      ∀ y ∈ cappedConstraint (0 : Space p.d) R,
        i11Law p (o9ptPointBad p D c εc AHc N mesh ε R y) ≤
          ENNReal.ofReal (Cc * Real.exp (-(2 * p.d * Real.log 64 + 1) * (scaleWin ε R).ncard))) :
    ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 64 ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (c7r2ChainPtEvent p D c εc AHc N mesh ε R) ≤ pUp / 192 := by
  intro pUp hpUp
  set B : ℝ := 2 * p.d * Real.log 64 + 1 with hB
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  set K : ℝ := 21 ^ p.d * Real.exp (2 * p.d * Real.log 64) * max Cc 0 with hK
  have hK0 : 0 ≤ K := by positivity
  have h192 : 0 ≤ 192 * K / pUp := by positivity
  set T : ℝ := Real.log (192 * K / pUp + 1) with hT
  have hT0 : 0 ≤ T := Real.log_nonneg (by linarith)
  have hKT : K * Real.exp (-T) ≤ pUp / 192 := by
    rw [Real.exp_neg, hT, Real.exp_log (by linarith), ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (192 * K / pUp + 1) * pUp = 192 * K + pUp := by field_simp
    nlinarith
  have hε₀64 : Real.exp (-(T + 1) * Real.log 64) ≤ 1 / 64 := by
    calc Real.exp (-(T + 1) * Real.log 64) ≤ Real.exp (-Real.log 64) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / 64 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  refine ⟨Real.exp (-(T + 1) * Real.log 64), Real.exp_pos _, hε₀64, fun ε hε R hR => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hεlt hε₀64
  set W := scaleWin ε R with hW
  have hWT : T ≤ W.ncard := by
    have hcount := HigherDimLQGMetric.s4c_scaleWin_count hε0 hε64 hR
    have : T + 1 < Real.logb 64 ε⁻¹ := by
      rw [Real.logb, Real.log_inv, lt_div_iff₀ hlog64]
      have := Real.log_lt_log hε0 hεlt
      rw [Real.log_exp] at this
      linarith
    linarith
  -- one representative point of `K_{0,R}` per grid cell
  set u : ℝ := ε ^ 2 * R / 2 with hu
  have hu0 : 0 < u := by positivity
  set M : ℕ := ⌈4 * R / u⌉₊ + 1 with hM
  set Kc : Set (Space p.d) := cappedConstraint (0 : Space p.d) R with hKc
  set G := (gridIndex p.d M).filter
    (fun k => ∃ y ∈ Kc, cubicalRadius (y - gridPoint u k) ≤ u / 2) with hG
  set rep : (Fin p.d → ℤ) → Space p.d := fun k =>
    if hk : ∃ y ∈ Kc, cubicalRadius (y - gridPoint u k) ≤ u / 2 then Classical.choose hk else 0
    with hrepdef
  have hrep : ∀ k ∈ G, rep k ∈ Kc ∧ cubicalRadius (rep k - gridPoint u k) ≤ u / 2 := by
    intro k hk
    rw [hG, Finset.mem_filter] at hk
    simp only [rep, hk.2, ↓reduceDIte]
    exact Classical.choose_spec hk.2
  have hsub : c7r2ChainPtEvent p D c εc AHc N mesh ε R ⊆
      ⋃ k ∈ G, o9ptPointBad p D c εc AHc N mesh ε R (rep k) := by
    intro ω hω
    by_contra hn
    apply hω
    intro x hx
    have hx4 : cubicalRadius x ≤ 4 * R := by
      have := hx.2; rwa [sub_zero] at this
    obtain ⟨k, hkI, hxk⟩ := exists_gridPoint_near hu0 hx4
    have hkG : k ∈ G := by
      rw [hG, Finset.mem_filter]
      exact ⟨hkI, x, hx, hxk⟩
    obtain ⟨-, hrk⟩ := hrep k hkG
    have hdist : cubicalRadius (rep k - x) < ε ^ 2 * R := by
      have h1 := cubicalRadius_sub_le (rep k) (gridPoint u k) x
      have h2 : cubicalRadius (gridPoint u k - x) = cubicalRadius (x - gridPoint u k) :=
        cubicalRadius_sub_comm _ _
      have h3 : u / 2 + u / 2 < ε ^ 2 * R := by rw [hu]; nlinarith [mul_pos (pow_pos hε0 2) hR]
      linarith
    have hng : ω ∉ o9ptPointBad p D c εc AHc N mesh ε R (rep k) := by
      intro hb
      apply hn
      simp only [mem_iUnion]
      exact ⟨k, hkG, hb⟩
    exact o9pt_bad_subset D c εc AHc N mesh hε0 hR hdist ω hng
  -- the number of representatives
  have hcard : (G.card : ℝ) ≤ 21 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
    have hGc : (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ p.d := by
      rw [← gridIndex_card]
      exact_mod_cast Finset.card_filter_le _ _
    have hε1' : 1 ≤ (ε⁻¹) ^ 2 := by
      have : 1 ≤ ε⁻¹ := by rw [one_le_inv₀ hε0]; linarith
      nlinarith
    have h2M : 2 * (M : ℝ) + 1 ≤ 21 * (ε⁻¹) ^ 2 := by
      have hM2 : (M : ℝ) ≤ 4 * R / u + 2 := by
        rw [hM]; push_cast
        linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * R / u by positivity)]
      have hRu : 4 * R / u = 8 * (ε⁻¹) ^ 2 := by
        rw [hu]; field_simp; ring
      rw [hRu] at hM2
      linarith
    have hinv := inv_le_exp_scaleWin hε0 hε64 hR
    have hpow : ((ε⁻¹) ^ 2) ^ p.d ≤ Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
      have h1 : (ε⁻¹) ^ 2 ≤ Real.exp ((W.ncard + 1) * Real.log 64) ^ 2 :=
        pow_le_pow_left₀ (inv_pos.mpr hε0).le hinv 2
      have h2 := pow_le_pow_left₀ (by positivity) h1 p.d
      calc ((ε⁻¹) ^ 2) ^ p.d ≤ (Real.exp ((W.ncard + 1) * Real.log 64) ^ 2) ^ p.d := h2
        _ = Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
            rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ p.d := hGc
      _ ≤ (21 * (ε⁻¹) ^ 2) ^ p.d := pow_le_pow_left₀ (by positivity) h2M p.d
      _ = 21 ^ p.d * ((ε⁻¹) ^ 2) ^ p.d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmeas : i11Law p (c7r2ChainPtEvent p D c εc AHc N mesh ε R) ≤
      ENNReal.ofReal (K * Real.exp (-(W.ncard : ℝ))) := by
    calc i11Law p (c7r2ChainPtEvent p D c εc AHc N mesh ε R) ≤ i11Law p (⋃ k ∈ G, _) :=
          measure_mono hsub
      _ ≤ ∑ k ∈ G, i11Law p _ := measure_biUnion_finset_le G _
      _ ≤ ∑ k ∈ G, ENNReal.ofReal (max Cc 0 * Real.exp (-B * W.ncard)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine (hpt R hR ε hε0 hε64 (rep k) (hrep k hk).1).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_pos _).le)
      _ = ENNReal.ofReal (G.card * (max Cc 0 * Real.exp (-B * W.ncard))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hX : 0 ≤ max Cc 0 * Real.exp (-B * W.ncard) :=
            mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
          calc (G.card : ℝ) * (max Cc 0 * Real.exp (-B * W.ncard))
              ≤ 21 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                  (max Cc 0 * Real.exp (-B * W.ncard)) := mul_le_mul_of_nonneg_right hcard hX
            _ = K * Real.exp (-(W.ncard : ℝ)) := by
                have : Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                    Real.exp (-B * W.ncard) =
                    Real.exp (2 * p.d * Real.log 64) * Real.exp (-(W.ncard : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add, hB]; congr 1; ring
                calc 21 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                      (max Cc 0 * Real.exp (-B * W.ncard))
                    = 21 ^ p.d * max Cc 0 * (Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                      Real.exp (-B * W.ncard)) := by ring
                  _ = _ := by rw [this, hK]; ring
  have hfin : K * Real.exp (-(W.ncard : ℝ)) ≤ pUp / 192 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK0).trans hKT
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hmeas.trans (ENNReal.ofReal_le_ofReal hfin))

/-! ## O9-Pt from the named hypothesis -/

/-- **O9-Pt (`T18F4O9PtC7`), CONDITIONAL on `O9PtPointInput`.** `εc₀`, `AHc` and (per lattice) `Cc`
from the hypothesis; `ε₀` the minimum of `o9pt_union`'s `ε₀` at the fixed depth `d + 1` and
`64^{−(d+1)/ν}`, below which `c7Nν ε ν ≥ d + 1` (`o9nu_depth_ge`) and the event at the mesoscopic
depth lies in the event at depth `d + 1` (`o9pt_chainPtEvent_anti`). The hypothesis `ν < 1` is not
used. -/
theorem o9pt_holds (p : Parameters) (H : O9PtPointInput p) : T18F4O9PtC7 p := by
  intro hQ D hD hDpre cD hcD κ hκ ν hν _hν1
  obtain ⟨εc₀, hεc₀, H⟩ := H hQ hD hDpre cD hcD κ hκ
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨AHc, hAHc, fun mesh hmesh pUp hpUp => ?_⟩
  obtain ⟨Cc, hCc⟩ := H mesh hmesh
  obtain ⟨ε₀, hε₀, -, H⟩ := o9pt_union D cD εc AHc (p.d + 1) mesh Cc hCc pUp hpUp
  set ε₁ : ℝ := Real.exp (-(((p.d + 1 : ℕ) : ℝ) / ν) * Real.log 64) with hε₁
  refine ⟨min ε₀ ε₁, lt_min hε₀ (Real.exp_pos _), fun ε hε R hR => ?_⟩
  have hN : p.d + 1 ≤ c7Nν ε ν :=
    o9nu_depth_ge hν (p.d + 1) hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _))
  exact le_trans (measureReal_mono (o9pt_chainPtEvent_anti D cD εc AHc hN mesh hε.1 hR))
    (H ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ R hR)

/-! ## The per-centre route (ruling Q67): the label's geometry at a fixed finest-grid centre -/

/-- **The label's box lies in the innermost hole of a fixed nearby centre** (deterministic geometry of
the per-centre route). If the centre `y` is within `ε²R/4` of the path point `x`, the label's site `g`
is within `64^{j+1}/2` of `x`, and `ε²R ≤ 64^j` (the window), then `|g − y|_∞ < 64^{j+1}` (so the dense
unit clause at radius `64^{j+1}`, cell factor `1`, compares `y`'s chain unit with `g`'s unit), and every
`w` of the label's box `|w − g|_∞ ≤ 3·64^{j+1}` lies in `obox y (4·64^{j+1})`, the hole of the
innermost shell of the chain at `y` down to level `j + 1`. -/
theorem o9pt_label_in_hole {d : ℕ} {x y g : Space d} {ε R : ℝ} {j : ℤ}
    (hxy : cubicalRadius (x - y) ≤ ε ^ 2 * R / 4) (hgx : cubicalRadius (g - x) < (64 : ℝ) ^ (j + 1) / 2)
    (hwin : ε ^ 2 * R ≤ (64 : ℝ) ^ j) :
    cubicalRadius (g - y) < (64 : ℝ) ^ (j + 1) ∧
      ∀ w : Space d, cubicalRadius (w - g) ≤ 3 * (64 : ℝ) ^ (j + 1) →
        cubicalRadius (w - y) < 4 * (64 : ℝ) ^ (j + 1) := by
  have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hj0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hgy : cubicalRadius (g - y) < (64 : ℝ) ^ (j + 1) := by
    have h1 := cubicalRadius_sub_le g x y
    rw [h64] at hgx ⊢
    linarith
  refine ⟨hgy, fun w hw => ?_⟩
  have h1 := cubicalRadius_sub_le w g y
  have h2 := cubicalRadius_sub_le g x y
  rw [h64] at hgx hw ⊢
  linarith

end PositiveQMetric

end

#print axioms PositiveQMetric.o9pt_chainPtEvent_anti
#print axioms PositiveQMetric.o9pt_bad_subset
#print axioms PositiveQMetric.o9pt_union
#print axioms PositiveQMetric.o9pt_holds
#print axioms PositiveQMetric.o9pt_label_in_hole
