import PositiveQMetric.S04.ErasureRelative
import PositiveQMetric.S07.Inputs

/-!
# SV-04.6 completed: the relative-domain anchor form of the erasure inequality (4.8)

Second prover PR-SV-04-B2. Lemma 4.3, paper p. 19, source text lines 1004–1036;
blueprint `blueprint/SV-04.md`, step SV-04.6.

The blueprint states SV-04.6 as an *internal relative-domain helper*: the fine
shell lower bound is required only for paths **inside** `Ω`
(from `B_r(z) ∩ Ω` to `S_{2r}(z) ∩ Ω`), the coarse density is compared with an
arbitrary positive **anchor** `λ_z` only at points of `Ω` in the cube
`B̄_{8(L+1)r}(z)`, and the densities only matter on `Ω`. Under these hypotheses

`a e^{-2η} / (12 √d (L+1)) · D_w(x,y;Ω) ≤ D_{wv}(x,y;Ω)`.

Main theorem: `erase_bad_clusters_anchor` (the blueprint's statement), derived from the
slightly stronger core `erase_bad_clusters_entry`, whose shell hypothesis concerns only paths
starting in the closed rounding cube `B̄_{r/2}(z)`. Neither needs compactness of `Ω`,
continuity of the densities, positivity of the densities off `Ω`, or `d ≥ 3` (the
separation forces `d ≥ 1`); `erase_bad_clusters_anchor_literal` records the blueprint's
literal hypothesis list as a special case.

The printed lemma's last sentence ("any fixed shell template and any fixed mesh-to-shell size
ratio") is proved for nested templates, `r/2 ≤ ρ₁ < ρ₂ ≤ 2r`, with the same constant:
`erase_bad_clusters_template` (sup-norm intermediate value theorem `exists_hit_lsph`).

Consequences proved here from the anchor form (the forward files are not edited):
* `erase_bad_clusters_local_of_anchor` and `erase_bad_clusters_of_anchor`: literally the
  statements of the forward prover's `S04.erase_bad_clusters_local` and
  `S04.erase_bad_clusters` (printed Lemma 4.3, ambient densities, anchor `w(z)`).
* `erase_bad_clusters_relative_lfpp`: the actual LFPP objects (`lfppDistOn` with
  densities `e^{ξφ}`, `e^{ξψ}` on a compact convex `U`), with the shell bound only
  for `U`-constrained distances and the oscillation of `φ` only on `U`.
* `s04WeightedErasureInput_holds`: §7's named input `S04WeightedErasureInput d`
  (`PositiveQMetric/S07/Inputs.lean:43`) for **every** `d` (the forward
  `S04.erase_bad_clusters_relative` needs `3 ≤ d`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)

namespace PositiveQMetric
namespace S04
namespace B2

variable {d : ℕ}

/-- Two-sided comparison of a positive number with a positive anchor from a log bound. -/
theorem bounds_of_log_anchor {x lam η : ℝ} (hx : 0 < x) (hlam : 0 < lam)
    (h : |Real.log x - Real.log lam| ≤ η) :
    Real.exp (-η) * lam ≤ x ∧ x ≤ Real.exp η * lam := by
  have hlo : Real.log lam - η ≤ Real.log x := by have := (abs_le.mp h).1; linarith
  have hhi : Real.log x ≤ η + Real.log lam := by have := (abs_le.mp h).2; linarith
  constructor
  · calc Real.exp (-η) * lam = Real.exp (Real.log lam - η) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlam]; ring
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlo
      _ = x := Real.exp_log hx
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (η + Real.log lam) := Real.exp_le_exp.mpr hhi
      _ = Real.exp η * lam := by rw [Real.exp_add, Real.exp_log hlam]

/-- A charged chord with endpoints in the convex domain `Ω`, both within the
cube `B̄_{8(L+1)r}(z)`, costs at most `6√d(L+1) r e^η λ_z`. Only the values of the
coarse density on `Ω ∩ B̄_{8(L+1)r}(z)` enter. -/
theorem charged_chord_le_anchor {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω)
    {w : Rd d → ℝ} {x y : Rd d} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {r η lam : ℝ} {L : ℕ} (hr : 0 < r) (hlam : 0 ≤ lam) (z : Fin d → ℤ)
    (hxy : ∀ j, |x j - y j| ≤ 6 * ((L : ℝ) + 1) * r)
    (hz : (∀ j, |x j - latPt r z j| ≤ r / 2) ∨ (∀ j, |y j - latPt r z j| ≤ r / 2))
    (hosc : ∀ u ∈ Ω, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      w u ≤ Real.exp η * lam) :
    (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      ENNReal.ofReal (6 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
        ENNReal.ofReal lam := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hbound : x ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) ∧
      y ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) := by
    rcases hz with hz | hz
    · constructor
      · intro j; have := hz j; nlinarith
      · intro j
        have htri := abs_sub_le (y j) (x j) (latPt r z j)
        have hxy' : |y j - x j| ≤ 6 * ((L : ℝ) + 1) * r := by
          simpa only [abs_sub_comm] using hxy j
        have := hz j; nlinarith
    · constructor
      · intro j
        have htri := abs_sub_le (x j) (y j) (latPt r z j)
        have := hz j; have := hxy j; nlinarith
      · intro j; have := hz j; nlinarith
  have hcost := weighted_chord_le hΩ hx hy (M := Real.exp η * lam)
    (fun t ht => hosc _ (segPath_mem_of_convex hΩ hx hy ht)
      (segPath_mem_of_convex (tn_convex_cbox _ _) hbound.1 hbound.2 ht))
  have hnorm := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hxy
  calc (euclideanExtMetric d).weightedDistOn w Ω (x, y)
      ≤ ENNReal.ofReal (Real.exp η * lam) *
        ENNReal.ofReal (Real.sqrt d * (6 * ((L : ℝ) + 1) * r)) :=
      hcost.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hnorm))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hlam),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- A completed good stopped segment of a path in `Ω` pays the relative fine shell
lower bound times the anchored lower bound of the coarse density. -/
theorem good_segment_cost_anchor {P : ℝ → Rd d} {a b r A η lam : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) (hA : 0 < A) (hlam : 0 ≤ lam)
    (hP : ContinuousOn P (Icc a b)) {Ω : Set (Rd d)} (hPΩ : MapsTo P (Icc a b) Ω)
    {w v : Rd d → ℝ} (hv : ∀ x ∈ Ω, 0 < v x) {L : ℕ} {i : ℕ} (hi : i < S.count)
    (hshell : ∀ (Q : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn Q (Icc s t) →
      MapsTo Q (Icc s t) Ω → Q s ∈ cbox (latPt r (S.center i)) (r / 2) →
      Q t ∈ lsph (latPt r (S.center i)) (2 * r) →
      ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v Q s t)
    (hosc : ∀ u ∈ Ω, u ∈ cbox (latPt r (S.center i)) (8 * ((L : ℝ) + 1) * r) →
      Real.exp (-η) * lam ≤ w u) :
    ENNReal.ofReal (r * A * Real.exp (-η)) * ENNReal.ofReal lam ≤
      HigherDimLQGMetric.weightedLength (fun z => w z * v z) P (S.time i) (S.time (i + 1)) := by
  have hsub : Icc (S.time i) (S.time (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (S.time_mem i (by omega)).1 (S.time_mem (i + 1) (by omega)).2
  have hstart : P (S.time i) ∈ cbox (latPt r (S.center i)) (r / 2) :=
    fun j => S.rounding i hi.le j
  have hfinish : P (S.time (i + 1)) ∈ lsph (latPt r (S.center i)) (2 * r) :=
    ⟨S.confined i hi.le (right_mem_Icc.mpr (S.monotone (Nat.le_succ i))), (S.completed i hi).2⟩
  have hfine := hshell P (S.time i) (S.time (i + 1)) (S.monotone (Nat.le_succ i))
    (hP.mono hsub) (hPΩ.mono_left hsub) hstart hfinish
  have hcoarse : ∀ t ∈ Icc (S.time i) (S.time (i + 1)),
      Real.exp (-η) * lam ≤ w (P t) := by
    intro t ht
    refine hosc (P t) (hPΩ (hsub ht)) ?_
    intro j
    have h1 := S.confined i hi.le ht j
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  calc ENNReal.ofReal (r * A * Real.exp (-η)) * ENNReal.ofReal lam
      = ENNReal.ofReal (Real.exp (-η) * lam) * ENNReal.ofReal (r * A) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (-η) * lam) *
        HigherDimLQGMetric.weightedLength v P (S.time i) (S.time (i + 1)) :=
      mul_le_mul' le_rfl hfine
    _ ≤ _ := mul_weightedLength_le_product hcoarse (fun t ht => (hv _ (hPΩ (hsub ht))).le)

/-- Coarse cost of the erased polygon, with every charged chord paid at its anchor. -/
theorem coarse_cost_anchor {P : ℝ → Rd d} {a b r η : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r)
    {L : ℕ} (hsmall : BadComponentsSmall bad L)
    {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) (hPΩ : MapsTo P (Icc a b) Ω)
    {w : Rd d → ℝ} (lam : (Fin d → ℤ) → ℝ)
    (hlam : ∀ i < C.count, 0 ≤ lam (S.center (C.index i)))
    (hosc : ∀ i < C.count, ∀ u ∈ Ω,
      u ∈ cbox (latPt r (S.center (C.index i))) (8 * ((L : ℝ) + 1) * r) →
      w u ≤ Real.exp η * lam (S.center (C.index i))) :
    (euclideanExtMetric d).weightedDistOn w Ω (P a, P b) ≤
      ENNReal.ofReal (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
        ∑ i ∈ Finset.range C.count, ENNReal.ofReal (lam (S.center (C.index i))) := by
  classical
  let B : ℝ≥0∞ := ENNReal.ofReal (6 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η)
  let mass : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (lam (S.center (C.index i)))
  have hpoint : ∀ i ≤ C.count, P (S.time (C.index i)) ∈ Ω := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [C.terminal, S.terminal]
      exact hPΩ ⟨(S.time_mem (S.count + 1) le_rfl).1.trans_eq S.terminal, le_rfl⟩
    · exact hPΩ (S.time_mem _ (by have := (C.good i hi).1; omega))
  have hPa : P a ∈ Ω := hPΩ (by
    have h := S.time_mem 0 (Nat.zero_le _)
    simpa only [S.initial] using h)
  have hbounds := C.chord_bounds hr hsmall
  have hinitial : weylDistOn w Ω (P a) (P (S.time (C.index 0))) ≤ B * mass 0 := by
    rw [← euclidean_weightedDistOn]
    exact charged_chord_le_anchor hΩ hPa (hpoint 0 (Nat.zero_le _)) hr
      (hlam 0 C.count_pos) (S.center (C.index 0)) hbounds.1
      (Or.inr (S.rounding _ (C.good 0 C.count_pos).1.le)) (hosc 0 C.count_pos)
  have hchord : ∀ i < C.count,
      weylDistOn w Ω (P (S.time (C.index i))) (P (S.time (C.index (i + 1)))) ≤
        B * mass i := by
    intro i hi
    rw [← euclidean_weightedDistOn]
    exact charged_chord_le_anchor hΩ (hpoint i hi.le) (hpoint (i + 1) hi) hr (hlam i hi)
      (S.center (C.index i)) (hbounds.2 i hi)
      (Or.inl (S.rounding _ (C.good i hi).1.le)) (hosc i hi)
  have hchain : ∀ n ≤ C.count,
      weylDistOn w Ω (P (S.time (C.index 0))) (P (S.time (C.index n))) ≤
        ∑ i ∈ Finset.range n, B * mass i := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [weylDistOn_self (hpoint 0 (Nat.zero_le _)), Finset.sum_range_zero]
    | succ n ih =>
      intro hn
      have htri := weylDistOn_triangle (w := w) (S := Ω)
        (P (S.time (C.index 0))) (P (S.time (C.index n))) (P (S.time (C.index (n + 1))))
      exact htri.trans (by
        rw [Finset.sum_range_succ]
        exact add_le_add (ih (by omega)) (hchord n hn))
  have hfirst : mass 0 ≤ ∑ i ∈ Finset.range C.count, mass i :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr C.count_pos)
  rw [euclidean_weightedDistOn]
  calc weylDistOn w Ω (P a) (P b)
      = weylDistOn w Ω (P a) (P (S.time (C.index C.count))) := by rw [C.terminal, S.terminal]
    _ ≤ weylDistOn w Ω (P a) (P (S.time (C.index 0))) +
        weylDistOn w Ω (P (S.time (C.index 0))) (P (S.time (C.index C.count))) :=
      weylDistOn_triangle _ _ _
    _ ≤ B * mass 0 + ∑ i ∈ Finset.range C.count, B * mass i :=
      add_le_add hinitial (hchain _ le_rfl)
    _ ≤ B * (∑ i ∈ Finset.range C.count, mass i) +
        B * (∑ i ∈ Finset.range C.count, mass i) := by
      rw [← Finset.mul_sum]
      exact add_le_add (mul_le_mul' le_rfl hfirst) le_rfl
    _ = _ := by
      rw [← add_mul]
      congr 1
      dsimp [B]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

/-- Fine cost: the disjoint stopped good time intervals pay their anchored shell
costs, even when their images overlap or their centers repeat. -/
theorem fine_cost_anchor {P : ℝ → Rd d} {a b r A η : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r) (hA : 0 < A)
    (hP : ContinuousOn P (Icc a b)) {Ω : Set (Rd d)} (hPΩ : MapsTo P (Icc a b) Ω)
    {w v : Rd d → ℝ} (hv : ∀ x ∈ Ω, 0 < v x) {L : ℕ}
    (lam : (Fin d → ℤ) → ℝ) (hlam : ∀ i < C.count, 0 ≤ lam (S.center (C.index i)))
    (hshell : ∀ i < C.count, ∀ (Q : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn Q (Icc s t) →
      MapsTo Q (Icc s t) Ω → Q s ∈ cbox (latPt r (S.center (C.index i))) (r / 2) →
      Q t ∈ lsph (latPt r (S.center (C.index i))) (2 * r) →
      ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v Q s t)
    (hosc : ∀ i < C.count, ∀ u ∈ Ω,
      u ∈ cbox (latPt r (S.center (C.index i))) (8 * ((L : ℝ) + 1) * r) →
      Real.exp (-η) * lam (S.center (C.index i)) ≤ w u) :
    ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (lam (S.center (C.index i)))) ≤
      HigherDimLQGMetric.weightedLength (fun z => w z * v z) P a b := by
  classical
  let f : ℕ → ℝ≥0∞ := fun i => HigherDimLQGMetric.weightedLength (fun z => w z * v z)
    P (S.time i) (S.time (i + 1))
  have hinj : Set.InjOn C.index (↑(Finset.range C.count) : Set ℕ) := by
    intro i hi j hj hij
    exact C.index_strict.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hsub : (Finset.range C.count).image C.index ⊆ Finset.range (S.count + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr ((C.good j (Finset.mem_range.mp hj)).1.trans (Nat.lt_succ_self _))
  calc ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (lam (S.center (C.index i))))
      ≤ ∑ i ∈ Finset.range C.count, f (C.index i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi =>
          good_segment_cost_anchor S hr hA (hlam i (Finset.mem_range.mp hi)) hP hPΩ hv
            (C.good i (Finset.mem_range.mp hi)).1
            (hshell i (Finset.mem_range.mp hi)) (hosc i (Finset.mem_range.mp hi))
    _ = ∑ i ∈ (Finset.range C.count).image C.index, f i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (S.count + 1), f i := Finset.sum_le_sum_of_subset hsub
    _ = _ := by
      dsimp [f]
      rw [SupercriticalConformalCovariance.Domain.sum_weightedLength_eq _ _ S.monotone,
        S.initial, S.terminal]

/-- **Core of SV-04.6 (entry-set form).** As `erase_bad_clusters_anchor`, but the fine
shell lower bound is required only for paths in `Ω` that start in the closed rounding cube
`B̄_{r/2}(z)` (the set where a stopped segment at `z` actually starts) and end on
`S_{2r}(z)`. This is the weakest shell hypothesis the stopping argument uses. -/
theorem erase_bad_clusters_entry {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (hw : ∀ x ∈ Ω, 0 < w x) (hv : ∀ x ∈ Ω, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (_hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z →
      ∀ (P : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn P (Icc s t) → MapsTo P (Icc s t) Ω →
        P s ∈ cbox (latPt r z) (r / 2) → P t ∈ lsph (latPt r z) (2 * r) →
        ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v P s t)
    (lam : (Fin d → ℤ) → ℝ) (hlam : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → 0 < lam z)
    (hosc : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → ∀ u ∈ Ω,
      u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (lam z)| ≤ η)
    {x y : Rd d} (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) := by
  classical
  have hcoord : ∃ j, 6 * ((L : ℝ) + 1) * r < |x j - y j| := by
    by_contra h
    push Not at h
    have hn : ‖WithLp.ofLp (x - y)‖ ≤ 6 * ((L : ℝ) + 1) * r :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h j)
    exact (not_le.mpr hsep) hn
  have hdpos : 0 < d := by
    obtain ⟨j, _⟩ := hcoord
    exact Fin.pos j
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hdpos)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hcoefficient :
      (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) = r * A * Real.exp (-η) := by
    have he : Real.exp (-2 * η) * Real.exp η = Real.exp (-η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    field_simp
    simpa only [neg_mul] using he
  rw [euclidean_weightedDistOn (fun z => w z * v z)]
  refine le_weylDistOn fun P hP h0 h1 hPΩ => ?_
  obtain ⟨S⟩ := exists_meshStops hr zero_le_one hP
  obtain ⟨C⟩ := S.exists_erasedChain (S.exists_good hr hsmall (by simpa only [h0, h1] using hcoord))
  have hrelevant : ∀ i < C.count, RelevantMeshCenter Ω r (S.center (C.index i)) := by
    intro i hi
    exact ⟨P (S.time (C.index i)), hPΩ (S.time_mem _ (by have := (C.good i hi).1; omega)),
      S.rounding _ (C.good i hi).1.le⟩
  have hgood : ∀ i < C.count, ¬ bad (S.center (C.index i)) := fun i hi => (C.good i hi).2
  have hlam' : ∀ i < C.count, 0 < lam (S.center (C.index i)) :=
    fun i hi => hlam _ (hrelevant i hi) (hgood i hi)
  have hbd : ∀ i < C.count, ∀ u ∈ Ω,
      u ∈ cbox (latPt r (S.center (C.index i))) (8 * ((L : ℝ) + 1) * r) →
      Real.exp (-η) * lam (S.center (C.index i)) ≤ w u ∧
        w u ≤ Real.exp η * lam (S.center (C.index i)) :=
    fun i hi u hu hcu => bounds_of_log_anchor (hw u hu) (hlam' i hi)
      (hosc _ (hrelevant i hi) (hgood i hi) u hu hcu)
  have hcoarse := coarse_cost_anchor C hr hsmall hΩ hPΩ lam (fun i hi => (hlam' i hi).le)
    (fun i hi u hu hcu => (hbd i hi u hu hcu).2)
  have hfine := fine_cost_anchor C hr hA hP hPΩ hv lam (fun i hi => (hlam' i hi).le)
    (fun i hi => hshell _ (hrelevant i hi) (hgood i hi))
    (fun i hi u hu hcu => (hbd i hi u hu hcu).1)
  rw [h0, h1] at hcoarse
  calc ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y)
      ≤ ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (ENNReal.ofReal (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
          ∑ i ∈ Finset.range C.count, ENNReal.ofReal (lam (S.center (C.index i)))) :=
      mul_le_mul' le_rfl hcoarse
    _ = ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (lam (S.center (C.index i)))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcoefficient]
    _ ≤ _ := hfine

/-- **SV-04.6, the blueprint's relative-domain anchor helper, exact (4.8).**
Mesh `rℤ^d`, bad components of at most `L` vertices (radius-three adjacency).
At every relevant good center `z` (some point of `Ω` rounds to `z`):
* every path **in `Ω`** from `B_r(z) ∩ Ω` to `S_{2r}(z) ∩ Ω` has `v`-length at least `r A`;
* a positive anchor `λ_z` satisfies `|log w(u) − log λ_z| ≤ η` for every `u ∈ Ω`
  with `|u − z|_∞ ≤ 8(L+1)r`.
Then for endpoints with `|x − y|_∞ > 6(L+1)r`,
`A e^{-2η}/(12√d(L+1)) · D_w(x,y;Ω) ≤ D_{wv}(x,y;Ω)` (actual Euclidean weighted
length distances constrained to `Ω`). Only the values of `w, v` on `Ω` matter. -/
theorem erase_bad_clusters_anchor {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (hw : ∀ x ∈ Ω, 0 < w x) (hv : ∀ x ∈ Ω, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z →
      ∀ (P : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn P (Icc s t) → MapsTo P (Icc s t) Ω →
        P s ∈ obox (latPt r z) r → P t ∈ lsph (latPt r z) (2 * r) →
        ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v P s t)
    (lam : (Fin d → ℤ) → ℝ) (hlam : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → 0 < lam z)
    (hosc : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → ∀ u ∈ Ω,
      u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (lam z)| ≤ η)
    {x y : Rd d} (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) :=
  erase_bad_clusters_entry hΩ w v hw hv r A η L hr hA hη bad hsmall
    (fun z hz hzg P s t hst hc hPΩ hs ht => hshell z hz hzg P s t hst hc hPΩ
      (fun j => lt_of_le_of_lt (hs j) (by linarith)) ht) lam hlam hosc hsep

/-- First crossing of a nested template: a path that starts in `B̄_{ρ₁}(c)` and ends on
`S_{2r}(c)`, with `ρ₁ < ρ₂ ≤ 2r`, has a time at which it lies on `S_{ρ₂}(c)` (sup-norm
intermediate value theorem). -/
theorem exists_hit_lsph {P : ℝ → Rd d} {s t : ℝ} (hst : s ≤ t) (hc : ContinuousOn P (Icc s t))
    {c : Rd d} {r ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂) (hρ₂ : ρ₂ ≤ 2 * r)
    (hs : P s ∈ cbox c ρ₁) (ht : P t ∈ lsph c (2 * r)) :
    ∃ u ∈ Icc s t, P u ∈ lsph c ρ₂ := by
  let g : ℝ → ℝ := fun u => ‖WithLp.ofLp (P u - c)‖
  have hg : ContinuousOn g (Icc s t) :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      (hc.sub continuousOn_const)
  have hgs : g s ≤ ρ₁ := (pi_norm_le_iff_of_nonneg hρ₁).mpr fun j => by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hs j
  have hgt : 2 * r ≤ g t := by
    obtain ⟨j, hj⟩ : ∃ j, 2 * r ≤ |P t j - c j| := by
      by_contra hn
      push Not at hn
      exact ht.2 hn
    refine hj.trans ?_
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (P t - c)) j
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hst hg ⟨hgs.trans hρ.le, hρ₂.trans hgt⟩
  refine ⟨u, hu, fun j => ?_, fun hin => ?_⟩
  · have := norm_le_pi_norm (WithLp.ofLp (P u - c)) j
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    change g u = ρ₂ at hgu
    exact this.trans hgu.le
  · have hlt : g u < ρ₂ := (pi_norm_lt_iff (hρ₁.trans_lt hρ)).mpr fun j => by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hin j
    exact (ne_of_lt hlt) hgu

/-- **The template clause of Lemma 4.3 for nested templates.** For a shell template
`(ρ₁, ρ₂)` with `r/2 ≤ ρ₁ < ρ₂ ≤ 2r` (in mesh units: any template between the rounding cube
and the stopping cube, any mesh-to-shell ratio in that range), a fine lower bound for paths in
`Ω` from `B̄_{ρ₁}(z)` to `S_{ρ₂}(z)` gives (4.8) with the **same** constant. -/
theorem erase_bad_clusters_template {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (hw : ∀ x ∈ Ω, 0 < w x) (hv : ∀ x ∈ Ω, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (ρ₁ ρ₂ : ℝ) (hρ₁ : r / 2 ≤ ρ₁) (hρ : ρ₁ < ρ₂) (hρ₂ : ρ₂ ≤ 2 * r)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z →
      ∀ (P : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn P (Icc s t) → MapsTo P (Icc s t) Ω →
        P s ∈ cbox (latPt r z) ρ₁ → P t ∈ lsph (latPt r z) ρ₂ →
        ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v P s t)
    (lam : (Fin d → ℤ) → ℝ) (hlam : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → 0 < lam z)
    (hosc : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → ∀ u ∈ Ω,
      u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (lam z)| ≤ η)
    {x y : Rd d} (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) := by
  refine erase_bad_clusters_entry hΩ w v hw hv r A η L hr hA hη bad hsmall ?_ lam hlam hosc hsep
  intro z hz hzg P s t hst hc hPΩ hs ht
  have hs' : P s ∈ cbox (latPt r z) ρ₁ := fun j => (hs j).trans hρ₁
  obtain ⟨u, hu, hPu⟩ := exists_hit_lsph hst hc (by linarith) hρ hρ₂ hs' ht
  have hsub : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
  exact (hshell z hz hzg P s u hu.1 (hc.mono hsub) (hPΩ.mono_left hsub) hs' hPu).trans
    (HigherDimLQGMetric.weightedLength_mono_interval le_rfl hu.1 hu.2)

/-- The blueprint's literal hypothesis list (nonempty compact convex `Ω`, densities
positive and continuous on `Ω`, endpoints in `Ω`) is a special case. -/
theorem erase_bad_clusters_anchor_literal {Ω : Set (Rd d)}
    (_hcompact : IsCompact Ω) (_hnonempty : Ω.Nonempty) (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (_hwc : ContinuousOn w Ω) (_hvc : ContinuousOn v Ω)
    (hw : ∀ x ∈ Ω, 0 < w x) (hv : ∀ x ∈ Ω, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z →
      ∀ (P : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn P (Icc s t) → MapsTo P (Icc s t) Ω →
        P s ∈ obox (latPt r z) r → P t ∈ lsph (latPt r z) (2 * r) →
        ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v P s t)
    (lam : (Fin d → ℤ) → ℝ) (hlam : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → 0 < lam z)
    (hosc : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → ∀ u ∈ Ω,
      u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (lam z)| ≤ η)
    {x y : Rd d} (_hx : x ∈ Ω) (_hy : y ∈ Ω)
    (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) :=
  erase_bad_clusters_anchor hΩ w v hw hv r A η L hr hA hη bad hsmall hshell lam hlam hosc hsep

/-- An unrestricted shell lower bound (infimum over `B_r(z) × S_{2r}(z)` of the
ambient `v`-distance) implies the relative path form used above. -/
theorem relative_shell_of_ambient {Ω : Set (Rd d)} {v : Rd d → ℝ} {r A : ℝ}
    {c : Rd d}
    (h : ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox c r) (y ∈ lsph c (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y)) :
    ∀ (P : ℝ → Rd d) (s t : ℝ), s ≤ t → ContinuousOn P (Icc s t) → MapsTo P (Icc s t) Ω →
      P s ∈ obox c r → P t ∈ lsph c (2 * r) →
      ENNReal.ofReal (r * A) ≤ HigherDimLQGMetric.weightedLength v P s t := by
  intro P s t hst hc _ hs ht
  have h1 := h.trans (iInf_le_of_le (P s) (iInf_le_of_le hs
    (iInf_le_of_le (P t) (iInf_le_of_le ht le_rfl))))
  rw [euclidean_weightedDistOn] at h1
  exact h1.trans (weylDistOn_le_of_curve hst hc (fun _ _ => mem_univ _))

/-- The forward statement `S04.erase_bad_clusters_local` (printed Lemma 4.3,
ambient densities, anchor `w(z)` at the mesh center) follows from the anchor form. -/
theorem erase_bad_clusters_local_of_anchor (_hd : 3 ≤ d) {Ω : Set (Rd d)}
    (_hcompact : IsCompact Ω) (_hnonempty : Ω.Nonempty) (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (_hwcont : Continuous w) (_hvcont : Continuous v)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r z) r) (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r z) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ z, RelevantMeshCenter Ω r z → ∀ u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η)
    {x y : Rd d} (_hx : x ∈ Ω) (_hy : y ∈ Ω)
    (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) :=
  erase_bad_clusters_anchor hΩ w v (fun x _ => hw x) (fun x _ => hv x) r A η L hr hA hη bad
    hsmall (fun z hz hzg => relative_shell_of_ambient (hshell z hz hzg))
    (fun z => w (latPt r z)) (fun _ _ _ => hw _)
    (fun z hz _ u _ hu => hosc z hz u hu) hsep

/-- The forward statement `S04.erase_bad_clusters` (global hypotheses) follows as well. -/
theorem erase_bad_clusters_of_anchor (hd : 3 ≤ d) {Ω : Set (Rd d)}
    (hcompact : IsCompact Ω) (hnonempty : Ω.Nonempty) (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (hwcont : Continuous w) (hvcont : Continuous v)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, ¬ bad z → ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r z) r) (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r z) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ z u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η)
    {x y : Rd d} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) :=
  erase_bad_clusters_local_of_anchor hd hcompact hnonempty hΩ w v hwcont hvcont hw hv
    r A η L hr hA hη bad hsmall (fun z _ => hshell z) (fun z _ => hosc z) hx hy hsep

/-- Exponential weighted distance on a compact convex set, as the real LFPP distance. -/
theorem euclidean_exp_distance_compact_convex (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    {U : Set (Space d)} (hUc : IsCompact U) (hUcv : Convex ℝ U) {x y : Space d}
    (hx : x ∈ U) (hy : y ∈ U) :
    (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z)) U (x, y) =
      ENNReal.ofReal (lfppDistOn ξ φ U x y) := by
  have h1 := weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex ξ ⟨φ, hφ⟩ hUc
    hUcv x y
  simp only [ContinuousMap.coe_mk] at h1
  rw [← h1, weightedDistanceIn_eq_ofReal ξ hφ (PcwJoined.of_convex hUcv hx hy)]

/-- **SV-04.6 on the actual LFPP objects, relative-domain form.** Densities `e^{ξφ}` and
`e^{ξψ}` with continuous `φ, ψ` on `Space d`; compact convex domain `U`. The shell
hypothesis is only on `U`-constrained real LFPP distances from `B_r(z) ∩ U` to
`S_{2r}(z) ∩ U`, at good centers to which some point of `U` rounds; the oscillation of
`φ` is controlled only between points of `U` at Euclidean distance `≤ 8√d(L+1)r`.
The anchor at `z` is `e^{ξφ(π_U z)}` with `π_U` the nearest-point projection. -/
theorem erase_bad_clusters_relative_lfpp :
    ∀ (ξ : ℝ), 0 < ξ → ∀ (φ ψ : Space d → ℝ), Continuous φ → Continuous ψ →
    ∀ (U : Set (Space d)), IsCompact U → Convex ℝ U →
    ∀ (r a osc : ℝ) (L : ℕ), 0 < r → 0 < a → 0 ≤ osc →
    ∀ bad : (Fin d → ℤ) → Prop, S04.BadComponentsSmall bad L →
    (∀ z, (∃ x ∈ U, ∀ i, |x i - HigherDimLFPP.DGZ.latPt r z i| ≤ r / 2) → ¬ bad z →
      ∀ x' ∈ U, x' ∈ obox (HigherDimLFPP.DGZ.latPt r z) r →
      ∀ y' ∈ U, y' ∈ lsph (HigherDimLFPP.DGZ.latPt r z) (2 * r) →
        r * a ≤ HigherDimLFPP.lfppDistOn ξ ψ U x' y') →
    (∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ 8 * Real.sqrt d * (L+1) * r →
      |φ x - φ y| ≤ osc) →
    ∀ x ∈ U, ∀ y ∈ U,
      (∃ i, 6 * ((L : ℝ)+1) * r < |x i - y i|) →
      a * Real.exp (-2*ξ*osc) / (12 * Real.sqrt d * (L+1)) *
        HigherDimLFPP.lfppDistOn ξ φ U x y ≤
          HigherDimLFPP.lfppDistOn ξ (φ + ψ) U x y := by
  intro ξ hξ φ ψ hφ hψ U hUc hUcv r a osc L hr ha hosc bad hsmall hshell hoscU x hx y hy hsep
  have hne : U.Nonempty := ⟨x, hx⟩
  let π := convexProj hne hUc hUcv
  have he := erase_bad_clusters_anchor (Ω := U) hUcv
    (fun z => Real.exp (ξ * φ z)) (fun z => Real.exp (ξ * ψ z))
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _)
    r a (ξ * osc) L hr ha (by positivity) bad hsmall ?shell
    (fun z => Real.exp (ξ * φ (π (latPt r z)))) (fun _ _ _ => Real.exp_pos _) ?osc
    (x := x) (y := y) ?sep
  case shell =>
    intro z hz hzg P s t hst hc hPU hs ht
    have hsU : P s ∈ U := hPU (left_mem_Icc.mpr hst)
    have htU : P t ∈ U := hPU (right_mem_Icc.mpr hst)
    have h1 := hshell z hz hzg (P s) hsU hs (P t) htU ht
    have h2 := euclidean_exp_distance_compact_convex ξ hψ hUc hUcv hsU htU
    rw [euclidean_weightedDistOn] at h2
    calc ENNReal.ofReal (r * a) ≤ ENNReal.ofReal (lfppDistOn ξ ψ U (P s) (P t)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = weylDistOn (fun z => Real.exp (ξ * ψ z)) U (P s) (P t) := h2.symm
      _ ≤ _ := weylDistOn_le_of_curve hst hc hPU
  case osc =>
    intro z _ _ u hu hcu
    simp only [Real.log_exp]
    have hdist : ‖u - π (latPt r z)‖ ≤ 8 * Real.sqrt d * ((L : ℝ) + 1) * r := by
      have hπu : π u = u := convexProj_of_mem hne hUc hUcv hu
      have h0 := convexProj_nonexpansive hne hUc hUcv u (latPt r z)
      rw [show convexProj hne hUc hUcv u = u from hπu] at h0
      refine h0.trans ?_
      have := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := u) (y := latPt r z)
        (s := 8 * ((L : ℝ) + 1) * r) (fun i => hcu i)
      calc ‖u - latPt r z‖ ≤ Real.sqrt d * (8 * ((L : ℝ) + 1) * r) := this
        _ = 8 * Real.sqrt d * ((L : ℝ) + 1) * r := by ring
    have h := hoscU u hu _ (convexProj_mem hne hUc hUcv _) (by exact_mod_cast hdist)
    rw [← mul_sub, abs_mul, abs_of_pos hξ]
    exact mul_le_mul_of_nonneg_left h hξ.le
  case sep =>
    obtain ⟨i, hi⟩ := hsep
    refine lt_of_lt_of_le hi ?_
    simpa using norm_le_pi_norm (WithLp.ofLp (x - y)) i
  have hprod : (fun z => Real.exp (ξ * φ z) * Real.exp (ξ * ψ z)) =
      fun z => Real.exp (ξ * (φ + ψ) z) := by
    funext z; rw [← Real.exp_add]; congr 1; simp only [Pi.add_apply]; ring
  rw [hprod, euclidean_exp_distance_compact_convex ξ hφ hUc hUcv hx hy,
    euclidean_exp_distance_compact_convex ξ (hφ.add hψ) hUc hUcv hx hy] at he
  have hc : 0 ≤ a * Real.exp (-2 * (ξ * osc)) / (12 * Real.sqrt d * ((L : ℝ) + 1)) := by
    positivity
  rw [← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (lfppDistOn_nonneg _ _ _ _ _)] at he
  have hexp : Real.exp (-2 * ξ * osc) = Real.exp (-2 * (ξ * osc)) := by ring_nf
  rw [hexp]
  exact_mod_cast he

/-- **§7's named input `S04WeightedErasureInput d` holds for every `d`** (no `d ≥ 3`):
the unrestricted crossing lower bound implies the relative `U`-constrained one. -/
theorem s04WeightedErasureInput_holds : S04WeightedErasureInput d := by
  intro ξ hξ φ ψ hφ hψ U hUc hUcv r a osc L hr ha hosc bad hsmall hshell hoscU x hx y hy hsep
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨i, _⟩ := hsep
    exact i.elim0
  refine erase_bad_clusters_relative_lfpp ξ hξ φ ψ hφ hψ U hUc hUcv r a osc L hr ha hosc
    bad hsmall ?_ hoscU x hx y hy hsep
  intro z hz hzg x' hx' hx'o y' hy' hy's
  obtain ⟨p, hp, hpz⟩ := hz
  have h1 := hshell z ⟨p, hp, fun i => (hpz i).trans (by linarith)⟩ hzg
  have h2 := (ENNReal.ofReal_le_ofReal h1).trans (ofReal_across_le_open_shell hd ξ hψ _ hr)
  have h3 := h2.trans (iInf_le_of_le x' (iInf_le_of_le hx'o
    (iInf_le_of_le y' (iInf_le_of_le hy's le_rfl))))
  have h4 : (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * ψ z)) univ (x', y') ≤
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * ψ z)) U (x', y') := by
    rw [euclidean_weightedDistOn, euclidean_weightedDistOn]
    exact weylDistOn_anti (subset_univ U)
  rw [euclidean_exp_distance_compact_convex ξ hψ hUc hUcv hx' hy'] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (lfppDistOn_nonneg _ _ _ _ _)).mp (h3.trans h4)

/-- Elaborator check: the anchor form proves the forward prover's exact statement
`S04.erase_bad_clusters_local` (its type, copied with `type_of%`). -/
theorem erase_bad_clusters_local_statement : type_of% @S04.erase_bad_clusters_local :=
  @erase_bad_clusters_local_of_anchor

/-- Elaborator check: the same for `S04.erase_bad_clusters`. -/
theorem erase_bad_clusters_statement : type_of% @S04.erase_bad_clusters :=
  @erase_bad_clusters_of_anchor

/-- Elaborator check: the forward `S04.erase_bad_clusters_relative` (which assumes
`3 ≤ d`) is implied by `s04WeightedErasureInput_holds`, which needs no dimension bound. -/
theorem erase_bad_clusters_relative_statement : type_of% @S04.erase_bad_clusters_relative :=
  fun {_d} _ => s04WeightedErasureInput_holds

end B2
end S04
end PositiveQMetric

#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_entry
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_anchor
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_template
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_local_of_anchor
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_of_anchor
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_relative_lfpp
#print axioms PositiveQMetric.S04.B2.s04WeightedErasureInput_holds
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_local_statement
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_statement
#print axioms PositiveQMetric.S04.B2.erase_bad_clusters_relative_statement
