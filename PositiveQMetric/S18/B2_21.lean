import PositiveQMetric.S18.B2_Inputs
import PositiveQMetric.S18.CoverSavings
import PositiveQMetric.S18.VisitedUniverse
import PositiveQMetric.S18.ActiveUnion
import PositiveQMetric.S18.CappedToBuffered

/-!
# SV-18.21: the union of shifted active labels has size `O(k)` (second backward prover)

Blueprint `SV-18.21`, Proposition 13.31, second half of the shifted-output
count and (13.31); paper text lines 4466–4482 (PDF p. 84):

> Fix one shifted target output `Z₀`, `|Z₀| ≤ k`. Every label outside `Z₀`
> active in any shifted output gives an `E_h` shortcut along the common path.
> Its interval and image are in its own working region, so such intervals are
> disjoint. If there are `n` of them, their total saving against `C` times
> original length is at least `(C − c₁)b(n − k)qS`. Insert these shortcuts and
> restore the target output using its original certified contacts. A shortcut
> is retained whole or swallowed whole, and target restoration adds at most
> `2A_rest kqS`. Thus `(C − c₁)b(n − k)qS ≤ 2A_rest kqS + δS`. [...]
> therefore `B_m(h) ≤ C_k q^(−(m−⌈κ₂m⌉))`. (13.31)

The forward prover proved the numerical ledger (`active_union_ledger`,
`active_union_le`) and the finite encoding (`shifted_family_card_le`,
`shifted_output_count`). This file proves the geometric content in between,
on the actual constrained metric `E_{h+f_{Z₀}}[K]` along the common path:

* `s18b2_mixed_ledger` — replacing finitely many ordered intervals of a path,
  each by a connection of prescribed cost, while every retained gap costs at
  most `C` per unit parameter length (a deterministic surgery inequality for
  the actual constrained infimum, no minimizer assumed);
* `s18b2_shortcut_intervals_ordered` — shortcut intervals whose images lie in
  pairwise disjoint working regions are ordered and disjoint;
* `s18b2_gap_of_cover` — retained gaps outside the target restoration
  intervals avoid the target positive supports, so the Weyl domination
  `E_{h+f_{Z₀}} ≤ E_h ≤ C D_h` there gives cost `≤ C` per unit length;
* `s18b2_swallowed_length_le` — swallowed shortcuts have total base length at
  most the total length of the restoration intervals swallowing them;
* `s18b2_shortcut_restoration_ledger` — the displayed inequality
  `(C−c₁) b |Act∖Z₀| q S ≤ 2A_rest k q S + δS` for the actual insertion of all
  shortcuts and restoration of the target, with keep-or-swallow;
* `s18b2_nearmax_lower` — near-maximality of the target together with
  `D_{h+f_{Z₀}}[K](q₁,q₂) ≥ L` (SV-18.20) gives the lower bound `CL − δS`;
* `s18b2_shifted_count_of_ledgers` — (13.31) for the literal union of the
  shifted outputs' active labels;
* `s18b2_unpinned_shifted_count` — the almost-sure form, which is
  `S18UnpinnedShiftedCountInput` (consumed by SV-18.22, `B2_22.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-! ## A deterministic replacement ledger with prescribed gap costs -/

/-- Replacement of finitely many ordered parameter intervals `[a_i,b_i] ⊆ [x,y]`
of a path `P` in `K`, each by a connection of `B[K]` cost `≤ cost_i`, while
every retained gap `[u,v]` (meeting no replaced interval's interior) costs
`≤ C (v-u)`. Then `B[K](P x, P y) ≤ C (y - x - Σ|I_i|) + Σ cost_i`. The bound is
for the actual constrained infimum. -/
theorem s18b2_mixed_ledger {X : Type*} (B : ExtMetric X) (K : Set X) (P : ℝ → K)
    {C : ℝ} (hC : 0 ≤ C) {ι : Type*} [DecidableEq ι] (a b cost : ι → ℝ)
    (t : Finset ι) :
    (∀ i ∈ t, ∀ j ∈ t, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
    (∀ i ∈ t, a i < b i) → (∀ i ∈ t, 0 ≤ cost i) →
    (∀ i ∈ t, B.internal K (P (a i), P (b i)) ≤ ENNReal.ofReal (cost i)) →
    ∀ x y : ℝ, x ≤ y → (∀ i ∈ t, x ≤ a i ∧ b i ≤ y) →
    (∀ u v, x ≤ u → u ≤ v → v ≤ y → (∀ i ∈ t, v ≤ a i ∨ b i ≤ u) →
      B.internal K (P u, P v) ≤ ENNReal.ofReal (C * (v - u))) →
    ∑ i ∈ t, (b i - a i) ≤ y - x ∧
      B.internal K (P x, P y) ≤
        ENNReal.ofReal (C * (y - x - ∑ i ∈ t, (b i - a i)) + ∑ i ∈ t, cost i) := by
  induction t using Finset.strongInduction with
  | H t ih =>
    intro hord hab hcost0 hrep x y hxy hin hgap
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, sub_zero, add_zero]
      refine ⟨by linarith, hgap x y le_rfl hxy le_rfl (fun i hi => absurd hi
        (Finset.notMem_empty i))⟩
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image t a hne
    let t' := t.erase i₀
    have ht't : t' ⊂ t := Finset.erase_ssubset hi₀
    have hmem : ∀ j ∈ t', j ∈ t := fun j hj => Finset.mem_of_mem_erase hj
    have hafter : ∀ j ∈ t', b i₀ ≤ a j := by
      intro j hj
      have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
      rcases hord i₀ hi₀ j (hmem j hj) (Ne.symm hji) with h | h
      · exact h
      · have h1 := hmin j (hmem j hj)
        have h2 := hab j (hmem j hj)
        linarith
    have hab₀ := hab i₀ hi₀
    obtain ⟨hx₀, hy₀⟩ := hin i₀ hi₀
    obtain ⟨hsum', hcost'⟩ := ih t' ht't
      (fun i hi j hj hij => hord i (hmem i hi) j (hmem j hj) hij)
      (fun i hi => hab i (hmem i hi)) (fun i hi => hcost0 i (hmem i hi))
      (fun i hi => hrep i (hmem i hi)) (b i₀) y hy₀
      (fun j hj => ⟨hafter j hj, (hin j (hmem j hj)).2⟩)
      (fun u v hu huv hv hfree => hgap u v (hx₀.trans (hab₀.le.trans hu)) huv hv
        (fun i hi => by
          by_cases hii : i = i₀
          · subst hii; exact Or.inr hu
          · exact hfree i (Finset.mem_erase.mpr ⟨hii, hi⟩)))
    have hsplit : ∑ i ∈ t, (b i - a i) = (b i₀ - a i₀) + ∑ i ∈ t', (b i - a i) :=
      (Finset.add_sum_erase t (fun i => b i - a i) hi₀).symm
    have hsplitc : ∑ i ∈ t, cost i = cost i₀ + ∑ i ∈ t', cost i :=
      (Finset.add_sum_erase t cost hi₀).symm
    have hc'0 : 0 ≤ ∑ i ∈ t', cost i :=
      Finset.sum_nonneg fun i hi => hcost0 i (hmem i hi)
    refine ⟨by rw [hsplit]; linarith, ?_⟩
    have hleft := hgap x (a i₀) le_rfl hx₀ (hab₀.le.trans hy₀)
      (fun i hi => Or.inl (hmin i hi))
    have hmid := hrep i₀ hi₀
    have hnn3 : 0 ≤ C * (y - b i₀ - ∑ i ∈ t', (b i - a i)) + ∑ i ∈ t', cost i := by
      have : 0 ≤ y - b i₀ - ∑ i ∈ t', (b i - a i) := by linarith
      positivity
    calc
      B.internal K (P x, P y) ≤
          B.internal K (P x, P (a i₀)) + B.internal K (P (a i₀), P (b i₀)) +
            B.internal K (P (b i₀), P y) :=
        (B.internal_triangle K (P x) (P (b i₀)) (P y)).trans
          (add_le_add (B.internal_triangle K (P x) (P (a i₀)) (P (b i₀))) le_rfl)
      _ ≤ ENNReal.ofReal (C * (a i₀ - x)) + ENNReal.ofReal (cost i₀) +
            ENNReal.ofReal (C * (y - b i₀ - ∑ i ∈ t', (b i - a i)) + ∑ i ∈ t', cost i) :=
        add_le_add (add_le_add hleft hmid) hcost'
      _ = ENNReal.ofReal (C * (y - x - ∑ i ∈ t, (b i - a i)) + ∑ i ∈ t, cost i) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC (by linarith)) (hcost0 i₀ hi₀),
          ← ENNReal.ofReal_add (by have := hcost0 i₀ hi₀; positivity) hnn3,
          hsplit, hsplitc]
        congr 1
        ring

/-! ## Geometric ingredients -/

/-- SV-18.21: "Its interval and image are in its own working region, so such
intervals are disjoint." Shortcut intervals whose images lie in pairwise
disjoint working regions are ordered. -/
theorem s18b2_shortcut_intervals_ordered {X σ : Type*} (P : ℝ → X)
    (Sh : Finset σ) (s t : σ → ℝ) (W : σ → Set X)
    (hst : ∀ i ∈ Sh, s i ≤ t i)
    (hmaps : ∀ i ∈ Sh, ∀ τ ∈ Icc (s i) (t i), P τ ∈ W i)
    (hW : ∀ i ∈ Sh, ∀ j ∈ Sh, i ≠ j → Disjoint (W i) (W j)) :
    ∀ i ∈ Sh, ∀ j ∈ Sh, i ≠ j → t i < s j ∨ t j < s i := by
  intro i hi j hj hij
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  let τ := max (s i) (s j)
  have hτi : τ ∈ Icc (s i) (t i) := ⟨le_max_left _ _, max_le (hst i hi) h1⟩
  have hτj : τ ∈ Icc (s j) (t j) := ⟨le_max_right _ _, max_le h2 (hst j hj)⟩
  exact Set.disjoint_left.mp (hW i hi j hj hij) (hmaps i hi τ hτi) (hmaps j hj τ hτj)

/-- SV-18.21, retained pieces: every visit of the common path to the target
positive supports `Tpos` lies inside an open restoration interval ("restore the
target output using its original certified contacts"); on pieces avoiding
`Tpos` the Weyl domination `E_{h+f_{Z₀}}[K] ≤ C · len_{D_h}` holds (the input
`hdom`). Then every retained gap meeting no restoration interval costs at most
`C` per unit parameter length of the unit-speed `D_h`-path. -/
theorem s18b2_gap_of_cover {X : Type*} (Dh Et : ExtMetric X) (K : Set X) (P : ℝ → K)
    {L C : ℝ} (hC : 0 ≤ C)
    (hunit : HasUnitSpeedOn (Dh.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (Tpos : Set X)
    (hdom : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → (∀ τ ∈ Icc u v, (P τ : X) ∉ Tpos) →
      Et.internal K (P u, P v) ≤ ENNReal.ofReal C * Dh.len (fun t => (P t : X)) u v)
    {τi : Type*} (T : Finset τi) (ℓ r : τi → ℝ)
    (hcover : ∀ τ ∈ Icc 0 L, (P τ : X) ∈ Tpos → ∃ j ∈ T, τ ∈ Ioo (ℓ j) (r j)) :
    ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → (∀ j ∈ T, v ≤ ℓ j ∨ r j ≤ u) →
      Et.internal K (P u, P v) ≤ ENNReal.ofReal (C * (v - u)) := by
  intro u v hu huv hv hfree
  have havoid : ∀ τ ∈ Icc u v, (P τ : X) ∉ Tpos := by
    intro τ hτ hin
    obtain ⟨j, hj, hτj⟩ := hcover τ ⟨hu.trans hτ.1, hτ.2.trans hv⟩ hin
    rcases hfree j hj with h | h
    · linarith [hτ.2, hτj.1]
    · linarith [hτ.1, hτj.2]
  have hlen : Dh.len (fun t => (P t : X)) u v = ENNReal.ofReal (v - u) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv
  calc Et.internal K (P u, P v) ≤ ENNReal.ofReal C * Dh.len (fun t => (P t : X)) u v :=
        hdom u v hu huv hv havoid
    _ = ENNReal.ofReal (C * (v - u)) := by rw [hlen, ENNReal.ofReal_mul hC]

/-- Swallowed shortcuts: each lies inside some restoration interval, and the
shortcuts are pairwise disjoint, so their total base length is at most the
total length of the restoration intervals. -/
theorem s18b2_swallowed_length_le {σ τi : Type*} [DecidableEq τi]
    (Sw : Finset σ) (s t : σ → ℝ) (T : Finset τi) (ℓ r : τi → ℝ)
    (hst : ∀ i ∈ Sw, s i ≤ t i)
    (hdisj : (Sw : Set σ).PairwiseDisjoint fun i => Ioo (s i) (t i))
    (hhost : ∀ i ∈ Sw, ∃ j ∈ T, ℓ j ≤ s i ∧ t i ≤ r j)
    (hℓr : ∀ j ∈ T, ℓ j ≤ r j) :
    ∑ i ∈ Sw, (t i - s i) ≤ ∑ j ∈ T, (r j - ℓ j) := by
  classical
  rcases Sw.eq_empty_or_nonempty with hSw | ⟨i₀, hi₀⟩
  · rw [hSw, Finset.sum_empty]
    exact Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hℓr j hj)
  obtain ⟨j₀, -, -⟩ := hhost i₀ hi₀
  have : Nonempty τi := ⟨j₀⟩
  choose! host hhostT hhostin using hhost
  rw [← Finset.sum_fiberwise_of_maps_to (g := host) hhostT]
  refine Finset.sum_le_sum fun j hj => ?_
  have hsub : ∀ i ∈ Sw.filter (fun i => host i = j), 0 ≤ s i - ℓ j ∧ t i - ℓ j ≤ r j - ℓ j := by
    intro i hi
    obtain ⟨hiS, hij⟩ := Finset.mem_filter.mp hi
    have := hhostin i hiS
    rw [hij] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hdisj' : ((Sw.filter (fun i => host i = j) : Finset σ) : Set σ).PairwiseDisjoint
      fun i => Ioo (s i - ℓ j) (t i - ℓ j) := by
    intro i hi i' hi' hii'
    have h := hdisj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi').1 hii'
    simp only [Function.onFun] at h ⊢
    rw [Set.disjoint_left] at h ⊢
    intro x hx hx'
    exact h (show x + ℓ j ∈ Ioo (s i) (t i) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hle := sum_length_disjoint_Ioo_le (Sw.filter (fun i => host i = j))
    (fun i => s i - ℓ j) (fun i => t i - ℓ j)
    (fun i hi => by linarith [hst i (Finset.mem_filter.mp hi).1]) hsub hdisj'
    (by linarith [hℓr j hj])
  simpa only [sub_sub_sub_cancel_right] using hle

/-! ## The SV-18.21 insertion/restoration inequality -/

/-- SV-18.21, the displayed inequality `(C−c₁)b(n−k)qS ≤ 2A_rest kqS + δS`, with
`Sh` the active labels outside the target (`n - k ≤ |Sh|`).

Data along the common unit-speed `D_h[K]`-path `P : [0,L] → K`:
* shortcuts `i ∈ Sh`: interval `[s_i,t_i] ⊆ [0,L]` with image in the working
  region `W_i` (pairwise disjoint), base length `≥ bqS`, and actual
  `E_{h+f_{Z₀}}[K]` connection of cost `≤ c₁ (t_i - s_i)` (the `E_h` shortcut
  inside `W_i`, where `f_{Z₀}` vanishes);
* target restorations `j ∈ T`, `|T| ≤ k`: nondegenerate ordered intervals
  `[ℓ_j,r_j] ⊆ [0,L]` with connection cost `R_j ≤ 2A_rest qS`; each shortcut is
  retained whole or swallowed whole (`hkeep`);
* retained gaps outside the restorations cost `≤ C` per unit length
  (`s18b2_gap_of_cover`);
* target near-maximality `E_{h+f_{Z₀}}[K](P 0, P L) ≥ CL − δS`
  (`s18b2_nearmax_lower`). -/
theorem s18b2_shortcut_restoration_ledger {X : Type*} (Et : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C c₁ b q S δ Arest : ℝ} {k : ℕ}
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ ≤ C) (hL : 0 ≤ L)
    {σ τi : Type*} [DecidableEq σ] [DecidableEq τi]
    (Sh : Finset σ) (s t : σ → ℝ) (W : σ → Set X)
    (hst : ∀ i ∈ Sh, 0 ≤ s i ∧ s i < t i ∧ t i ≤ L)
    (hmaps : ∀ i ∈ Sh, ∀ τ ∈ Icc (s i) (t i), (P τ : X) ∈ W i)
    (hW : ∀ i ∈ Sh, ∀ j ∈ Sh, i ≠ j → Disjoint (W i) (W j))
    (hbase : ∀ i ∈ Sh, b * q * S ≤ t i - s i)
    (hshort : ∀ i ∈ Sh, Et.internal K (P (s i), P (t i)) ≤ ENNReal.ofReal (c₁ * (t i - s i)))
    (T : Finset τi) (ℓ r R : τi → ℝ)
    (hℓr : ∀ j ∈ T, 0 ≤ ℓ j ∧ ℓ j < r j ∧ r j ≤ L)
    (hTord : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → r j ≤ ℓ j' ∨ r j' ≤ ℓ j)
    (hkeep : ∀ i ∈ Sh, ∀ j ∈ T, (t i ≤ ℓ j ∨ r j ≤ s i) ∨ (ℓ j ≤ s i ∧ t i ≤ r j))
    (hR0 : ∀ j ∈ T, 0 ≤ R j) (hR : ∀ j ∈ T, R j ≤ 2 * Arest * q * S) (hTk : T.card ≤ k)
    (hX : 0 ≤ 2 * Arest * q * S)
    (hrest : ∀ j ∈ T, Et.internal K (P (ℓ j), P (r j)) ≤ ENNReal.ofReal (R j))
    (hgap : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → (∀ j ∈ T, v ≤ ℓ j ∨ r j ≤ u) →
      Et.internal K (P u, P v) ≤ ENNReal.ofReal (C * (v - u)))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤ Et.internal K (P 0, P L)) :
    (C - c₁) * b * (Sh.card : ℝ) * q * S ≤ 2 * Arest * k * q * S + δ * S := by
  classical
  have hC : 0 ≤ C := hc₁.trans hc₁C
  -- kept and swallowed shortcuts
  let kept := Sh.filter (fun i => ∀ j ∈ T, t i ≤ ℓ j ∨ r j ≤ s i)
  let sw := Sh.filter (fun i => ¬ ∀ j ∈ T, t i ≤ ℓ j ∨ r j ≤ s i)
  have hkeptSh : ∀ i ∈ kept, i ∈ Sh := fun i hi => (Finset.mem_filter.mp hi).1
  have hswSh : ∀ i ∈ sw, i ∈ Sh := fun i hi => (Finset.mem_filter.mp hi).1
  have hordSh := s18b2_shortcut_intervals_ordered (fun τ => (P τ : X)) Sh s t W
    (fun i hi => (hst i hi).2.1.le) hmaps hW
  -- the mixed family
  let a : σ ⊕ τi → ℝ := Sum.elim s ℓ
  let bb : σ ⊕ τi → ℝ := Sum.elim t r
  let cost : σ ⊕ τi → ℝ := Sum.elim (fun i => c₁ * (t i - s i)) R
  let fam : Finset (σ ⊕ τi) := kept.disjSum T
  have hord : ∀ i ∈ fam, ∀ j ∈ fam, i ≠ j → bb i ≤ a j ∨ bb j ≤ a i := by
    intro i hi j hj hij
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fam, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj
    · have hne : i ≠ j := fun h => hij (h ▸ rfl)
      rcases hordSh i (hkeptSh i hi) j (hkeptSh j hj) hne with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    · exact (Finset.mem_filter.mp hi).2 j hj
    · exact ((Finset.mem_filter.mp hj).2 i hi).symm
    · exact hTord i hi j hj (fun h => hij (h ▸ rfl))
  have hab : ∀ i ∈ fam, a i < bb i := by
    intro i hi
    rcases i with i | i <;> simp only [fam, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
    · exact (hst i (hkeptSh i hi)).2.1
    · exact (hℓr i hi).2.1
  have hcost0 : ∀ i ∈ fam, 0 ≤ cost i := by
    intro i hi
    rcases i with i | i <;> simp only [fam, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
    · have := (hst i (hkeptSh i hi)).2.1
      show 0 ≤ c₁ * (t i - s i)
      exact mul_nonneg hc₁ (by linarith)
    · exact hR0 i hi
  have hrep : ∀ i ∈ fam, Et.internal K (P (a i), P (bb i)) ≤ ENNReal.ofReal (cost i) := by
    intro i hi
    rcases i with i | i <;> simp only [fam, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
    · exact hshort i (hkeptSh i hi)
    · exact hrest i hi
  have hin : ∀ i ∈ fam, 0 ≤ a i ∧ bb i ≤ L := by
    intro i hi
    rcases i with i | i <;> simp only [fam, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
    · exact ⟨(hst i (hkeptSh i hi)).1, (hst i (hkeptSh i hi)).2.2⟩
    · exact ⟨(hℓr i hi).1, (hℓr i hi).2.2⟩
  have hgap' : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → (∀ i ∈ fam, v ≤ a i ∨ bb i ≤ u) →
      Et.internal K (P u, P v) ≤ ENNReal.ofReal (C * (v - u)) :=
    fun u v hu huv hv hfree => hgap u v hu huv hv fun j hj =>
      hfree (Sum.inr j) (Finset.inr_mem_disjSum.mpr hj)
  obtain ⟨-, hbound⟩ := s18b2_mixed_ledger Et K P hC a bb cost fam hord hab hcost0 hrep
    0 L hL hin hgap'
  -- evaluate the sums over the mixed family
  have hsumlen : ∑ i ∈ fam, (bb i - a i) =
      ∑ i ∈ kept, (t i - s i) + ∑ j ∈ T, (r j - ℓ j) := by
    simp only [fam, Finset.sum_disjSum, a, bb, Sum.elim_inl, Sum.elim_inr]
  have hsumcost : ∑ i ∈ fam, cost i = c₁ * ∑ i ∈ kept, (t i - s i) + ∑ j ∈ T, R j := by
    simp only [fam, Finset.sum_disjSum, cost, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
  rw [hsumlen, hsumcost] at hbound
  -- swallowed shortcuts fit inside the restoration intervals
  have hswdisj : (sw : Set σ).PairwiseDisjoint fun i => Ioo (s i) (t i) := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rcases hordSh i (hswSh i hi) j (hswSh j hj) hij with h | h
    · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.2, hx'.1]
    · exact Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.1, hx'.2]
  have hhost : ∀ i ∈ sw, ∃ j ∈ T, ℓ j ≤ s i ∧ t i ≤ r j := by
    intro i hi
    have hnot := (Finset.mem_filter.mp hi).2
    push Not at hnot
    obtain ⟨j, hj, h1, h2⟩ := hnot
    rcases hkeep i (hswSh i hi) j hj with h | h
    · rcases h with h | h
      · exact absurd h (not_le.mpr h1)
      · exact absurd h (not_le.mpr h2)
    · exact ⟨j, hj, h⟩
  have hswle := s18b2_swallowed_length_le sw s t T ℓ r
    (fun i hi => (hst i (hswSh i hi)).2.1.le) hswdisj hhost (fun j hj => (hℓr j hj).2.1.le)
  -- the real inequality
  set A := ∑ i ∈ kept, (t i - s i) with hAdef
  set Bs := ∑ i ∈ sw, (t i - s i) with hBdef
  set Tl := ∑ j ∈ T, (r j - ℓ j) with hTdef
  set Rs := ∑ j ∈ T, R j with hRdef
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun i hi => by
    linarith [(hst i (hswSh i hi)).2.1]
  have hRs : Rs ≤ k * (2 * Arest * q * S) := by
    calc Rs ≤ ∑ _j ∈ T, 2 * Arest * q * S := Finset.sum_le_sum hR
      _ = T.card * (2 * Arest * q * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (2 * Arest * q * S) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hTk) hX
  have hrhs0 : 0 ≤ C * (L - (A + Tl)) + (c₁ * A + Rs) := by
    have hfit := (s18b2_mixed_ledger Et K P hC a bb cost fam hord hab hcost0 hrep
      0 L hL hin hgap').1
    rw [hsumlen] at hfit
    have : 0 ≤ c₁ * A := mul_nonneg hc₁ (Finset.sum_nonneg fun i hi => by
      linarith [(hst i (hkeptSh i hi)).2.1])
    have : 0 ≤ Rs := Finset.sum_nonneg hR0
    have : 0 ≤ C * (L - (A + Tl)) := mul_nonneg hC (by linarith)
    linarith
  have hreal : C * L - δ * S ≤ C * (L - (A + Tl)) + (c₁ * A + Rs) := by
    have h := hnear.trans hbound
    rw [sub_zero] at h
    exact (ENNReal.ofReal_le_ofReal_iff hrhs0).mp (by simpa only [add_assoc] using h)
  have hsplit : ∑ i ∈ Sh, (t i - s i) = A + Bs :=
    (Finset.sum_filter_add_sum_filter_not Sh _ _).symm
  have hcard : (Sh.card : ℝ) * (b * q * S) ≤ ∑ i ∈ Sh, (t i - s i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hbase
  have hCc : 0 ≤ C - c₁ := sub_nonneg.mpr hc₁C
  have hmain : (C - c₁) * (A + Bs) ≤ Rs + δ * S := by
    have h1 : C * Bs ≤ C * Tl := mul_le_mul_of_nonneg_left hswle hC
    nlinarith [mul_nonneg hc₁ hBs0]
  calc (C - c₁) * b * (Sh.card : ℝ) * q * S = (C - c₁) * ((Sh.card : ℝ) * (b * q * S)) := by ring
    _ ≤ (C - c₁) * (A + Bs) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_left hcard hCc
    _ ≤ Rs + δ * S := hmain
    _ ≤ k * (2 * Arest * q * S) + δ * S := by linarith
    _ = 2 * Arest * k * q * S + δ * S := by ring

/-- SV-18.21, the lower bound used in the ledger: near-maximality of the target
output event `A_{Z₀}` at `h+f_{Z₀}`, `E_{h+f}[K](q₁,q₂) ≥ C D_{h+f}[K](q₁,q₂) − δS`
(stated without real subtraction), together with SV-18.20's
`D_{h+f_{Z₀}}[K](q₁,q₂) ≥ L` (from (13.29)), gives `E_{h+f}[K](q₁,q₂) ≥ CL − δS`. -/
theorem s18b2_nearmax_lower {Dt Et : ℝ≥0∞} {C L δS : ℝ} (hC : 0 ≤ C) (hδS : 0 ≤ δS)
    (hnear : ENNReal.ofReal C * Dt ≤ Et + ENNReal.ofReal δS)
    (hL : ENNReal.ofReal L ≤ Dt) :
    ENNReal.ofReal (C * L - δS) ≤ Et := by
  rw [ENNReal.ofReal_sub _ hδS, tsub_le_iff_right]
  calc ENNReal.ofReal (C * L) ≤ ENNReal.ofReal C * ENNReal.ofReal L := (ENNReal.ofReal_mul hC).le
    _ ≤ ENNReal.ofReal C * Dt := mul_le_mul' le_rfl hL
    _ ≤ Et + ENNReal.ofReal δS := hnear

/-! ## The count (13.31) for the literal union of active labels -/

/-- SV-18.21, (13.31): let `family` be the shifted outputs of size `m` (each a
subset of the common visited universe `V`, `|V| ≤ H₀/q`, SV-18.20), `activeOf Z ⊆ Z`
the labels active for `Z`, with `|activeOf Z| ≥ r = ⌈κ₂m⌉` (SV-18.18), and
`Act = ⋃_Z activeOf Z` the union of shifted active labels. If for one (any)
target `Z₀` the shortcut/restoration ledger holds for the active labels outside
`Z₀` (`s18b2_shortcut_restoration_ledger`), then
`B_m ≤ 2^(⌈H₁k⌉) max(1,H₀)^k q^(−(m−r))`, `H₁ = 1 + (2A_rest+2)/((C−c₁)b)`.
With no target output the count is `0`. -/
theorem s18b2_shifted_count_of_ledgers {α : Type*} [DecidableEq α]
    (visited : Finset α) (family : Finset (Finset α)) (activeOf : Finset α → Finset α)
    (m r k : ℕ) {H₀ q C c₁ b Arest S δ ε : ℝ}
    (hvisited : ∀ Z ∈ family, Z ⊆ visited) (hsize : ∀ Z ∈ family, Z.card = m)
    (hactSub : ∀ Z ∈ family, activeOf Z ⊆ Z)
    (hactive : ∀ Z ∈ family, r ≤ (activeOf Z).card)
    (hvis : (visited.card : ℝ) ≤ H₀ / q)
    (hq : 0 < q) (hrm : r ≤ m) (hmk : m ≤ k) (hk : 1 ≤ k)
    (hCc : c₁ < C) (hb : 0 < b) (hS : 0 < S) (hδ : δ / q ≤ 2 * ε) (hε : ε ≤ 1)
    (hledger : ∀ Z₀ ∈ family,
      (C - c₁) * b * (((family.biUnion activeOf) \ Z₀).card : ℝ) * q * S ≤
        2 * Arest * k * q * S + δ * S) :
    (family.card : ℝ) ≤
      2 ^ ⌈(1 + (2 * Arest + 2) / ((C - c₁) * b)) * k⌉₊ * max 1 H₀ ^ k *
        q ^ (-((m : ℝ) - r)) := by
  rcases family.eq_empty_or_nonempty with hempty | ⟨Z₀, hZ₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ max 1 H₀ := le_trans zero_le_one (le_max_left _ _)
    positivity
  set act := family.biUnion activeOf with hact
  have hsd : (act.card : ℝ) - k ≤ ((act \ Z₀).card : ℝ) := by
    have h1 : act.card ≤ (act \ Z₀).card + Z₀.card := Finset.card_le_card_sdiff_add_card
    have h2 : Z₀.card ≤ k := (hsize Z₀ hZ₀).le.trans hmk
    have : (act.card : ℝ) ≤ (act \ Z₀).card + k := by exact_mod_cast h1.trans (by omega)
    linarith
  have hpos : 0 ≤ (C - c₁) * b * q * S := by
    have := sub_pos.mpr hCc
    positivity
  have hled : (C - c₁) * b * ((act.card : ℝ) - k) * q * S ≤ 2 * Arest * k * q * S + δ * S := by
    have h := hledger Z₀ hZ₀
    have : (C - c₁) * b * ((act.card : ℝ) - k) * q * S ≤
        (C - c₁) * b * ((act \ Z₀).card : ℝ) * q * S := by
      have e1 : (C - c₁) * b * ((act.card : ℝ) - k) * q * S =
          ((C - c₁) * b * q * S) * ((act.card : ℝ) - k) := by ring
      have e2 : (C - c₁) * b * ((act \ Z₀).card : ℝ) * q * S =
          ((C - c₁) * b * q * S) * ((act \ Z₀).card : ℝ) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hsd hpos
    linarith
  have hH := active_union_le hCc hb hq hS hδ hε hk hled
  have hactive' : ∀ Z ∈ family, r ≤ (Z ∩ act).card := by
    intro Z hZ
    refine (hactive Z hZ).trans (Finset.card_le_card ?_)
    intro x hx
    exact Finset.mem_inter.mpr ⟨hactSub Z hZ hx, Finset.mem_biUnion.mpr ⟨Z, hZ, hx⟩⟩
  exact shifted_output_count act visited family m r k hvisited hsize hactive' hH hvis hq hrm hmk

open Classical in
/-- SV-18.21, almost-sure form: for every endpoint pair, bin and size, almost
surely the shifted outputs `{Z ∈ U : h+f_Z ∈ A_Z}` carry the SV-18.18/18.20
structure (common visited universe of size `≤ H₀/q`, active labels) and the
SV-18.21 ledger at every target. Then SV-18.21's conclusion
`S18UnpinnedShiftedCountInput` holds with `C_k = 2^(⌈H₁k⌉) max(1,H₀)^k`. -/
theorem s18b2_unpinned_shifted_count {d : ℕ} {Ω ι β α : Type*} [MeasurableSpace Ω]
    [DecidableEq α] (P : Measure Ω) (h : Ω → Distribution d)
    (menu : Finset ι) (bins : Finset β) (r k : ℕ) (hk : 1 ≤ k)
    (U : ι → β → ℕ → Finset (Finset α)) (A : ι → β → ℕ → Finset α → Set (Distribution d))
    (F : ι → β → ℕ → Finset α → C(Space d, ℝ)) (q : β → ℝ) (active : ℕ → ℕ)
    {H₀ C c₁ b Arest δ ε : ℝ} (hCc : c₁ < C) (hb : 0 < b) (hε : ε ≤ 1)
    (hq : ∀ b' ∈ bins, 0 < q b' ∧ δ / q b' ≤ 2 * ε)
    (hsize : ∀ e b' m, ∀ Z ∈ U e b' m, Z.card = m)
    (hrk : ∀ m ∈ Finset.Icc r k, active m ≤ m)
    (hgeom : ∀ e ∈ menu, ∀ b' ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ∃ (visited : Finset α) (activeOf : Finset α → Finset α) (S : ℝ), 0 < S ∧
        (visited.card : ℝ) ≤ H₀ / q b' ∧
        ∀ Z ∈ (U e b' m).filter (fun Z =>
            HigherDimLQGMetric.addFun (h ω) (F e b' m Z) ∈ A e b' m Z),
          Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ active m ≤ (activeOf Z).card ∧
          (C - c₁) * b * ((((U e b' m).filter (fun Z =>
              HigherDimLQGMetric.addFun (h ω) (F e b' m Z) ∈ A e b' m Z)).biUnion activeOf \
                Z).card : ℝ) * q b' * S ≤
            2 * Arest * k * q b' * S + δ * S) :
    S18UnpinnedShiftedCountInput P h menu bins r k U A F q active
      (2 ^ ⌈(1 + (2 * Arest + 2) / ((C - c₁) * b)) * k⌉₊ * max 1 H₀ ^ k) := by
  intro e he b' hb' m hm
  obtain ⟨hq0, hδq⟩ := hq b' hb'
  have hmk := (Finset.mem_Icc.mp hm).2
  filter_upwards [hgeom e he b' hb' m hm] with ω hω
  obtain ⟨visited, activeOf, S, hS, hvis, hfam⟩ := hω
  have := s18b2_shifted_count_of_ledgers visited
    ((U e b' m).filter (fun Z => HigherDimLQGMetric.addFun (h ω) (F e b' m Z) ∈ A e b' m Z))
    activeOf m (active m) k
    (fun Z hZ => (hfam Z hZ).1)
    (fun Z hZ => hsize e b' m Z (Finset.mem_filter.mp hZ).1)
    (fun Z hZ => (hfam Z hZ).2.1) (fun Z hZ => (hfam Z hZ).2.2.1) hvis hq0
    (hrk m hm) hmk hk hCc hb hS hδq hε (fun Z hZ => (hfam Z hZ).2.2.2)
  convert this using 1

end PositiveQMetric

#print axioms PositiveQMetric.s18b2_mixed_ledger
#print axioms PositiveQMetric.s18b2_shortcut_intervals_ordered
#print axioms PositiveQMetric.s18b2_gap_of_cover
#print axioms PositiveQMetric.s18b2_swallowed_length_le
#print axioms PositiveQMetric.s18b2_shortcut_restoration_ledger
#print axioms PositiveQMetric.s18b2_nearmax_lower
#print axioms PositiveQMetric.s18b2_shifted_count_of_ledgers
#print axioms PositiveQMetric.s18b2_unpinned_shifted_count
