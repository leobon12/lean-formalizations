import SmallParameterAllDim.R2.Routing.Lead0
import SmallParameterAllDim.R2.Routing.Assembly

/-!
# The planar leads, packet (f): lead 1 (packet LEAD-EF; `planning/reports/RB-LEAD2.md` §2.5, §2.8)

Lead 1 runs from the port stub of `p₁ = m + L u` to the rounded tip `ĝ₁ = gridRound ν o (γ 1)` in the complement of
lead 0. Given lead 0's rook part `z₀` with its split index `i₀` (as produced by `exists_lead0`), this file builds the
**rook part** of lead 1: a rook path on the lattice `Λ₁ = ĝ₁ + hℤ²` from the stub corner `w₁ = w₂¹` to `ĝ₁`, whose
non-run edges stay `> δ₀ - 2h` away from every edge of `z₀` and `> ρ - 2h` away from `γ[0, 1 - t₀]`.

**One Janiszewski step with a convex intersection** (RB-LEAD2.md §2.5, with the obstacle of §2.8):
* `A = cthickening ρ γ[0, 1 - t₀] ∪` the `δ₀`-stadiums of the near edges `j ≥ i₀` of `z₀`;
* `B =` the `δ₀`-tube of the far edges `j < i₀` of `z₀` (`polyTube δ₀ z₀ i₀`);
* the **frame** `F = B̄(c, R) \ Ω₁` (the open convex domain `Ω₁` replaces the clamp T4 of §2.5: a path avoiding `F`
  and starting in `Ω₁` stays in `Ω₁`).

`B ∩ F` is the part of the first stadium (around `[w₀, run₀ 1]`) of depth `≤ D` (convex), `A ∩ F = ∅`, and
`A ∩ B` is the intersection of the two stadiums at the junction vertex `z₀ i₀` (convex) or empty. The endpoints
`ĝ₁` and `e₁ = run₁ J₁` are joined off `B` by (T3) `joinedIn_compl_polyTube`, off `F` inside `Ω₁`, and off `A` by
planar Lemma 4.1′ for `γ[0, 1 - t₀]` (clearance `Cl = clr A α β U` exceeds every radius of `A`). Two applications of
`janiszewski_two` give a path in `Ω₁ \ (A ∪ B)`; `exists_rook_walk` and `exists_rookPath_of_walk_pred` turn it, after
lead 1's run, into a rook path.

Main result: `exists_lead1` (namespace `SmallParameterAllDim.R2.Routing.LeadEF`).

**Instantiation (last section).** `leadChainsInput : LeadChainsInput` feeds `exists_lead0` and `exists_lead1` with the
stubs `leadStub0`/`leadStub1` of packet (d) (`Ports.lean`), the spacings `h = νM₁` (`leadSpacing`), `H = 5h`, the
constants `δ₀ = 11h/5`, `ρ = 11r + 2h`, `ρT = ρ + H + δ₀`, runs of length 3, and the open convex box domains
`Ω₀ = frameDom m (L - κ₀) …`, `Ω₁ = frameDom m (L - κ₁) …` (`κ₁ = 2h + r/√2`, `κ₀ = κ₁ + 2H + δ₀`).
`exists_leads_two : LeadsInput 2` (namespace `SmallParameterAllDim.R2.Routing`) then follows from LEAD-DG's
`exists_leads_two_of_chains` (`Assembly.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid arcModuli_truncate)
open HigherDimLQGContinuity.Topology (ArcModuli clearanceConst)
open SmallParameterAllDim.R2.Topology (lemma41_clearance_explicit_two janiszewski_two)
open HigherDimLQGContinuity.Routing (gridRound leadR leadU leadR_pos leadU_pos leadU_le_L leadU_le_pow
  norm_gridRound_sub_le arcModuli_le_norm_sub)

namespace SmallParameterAllDim.R2.Routing

namespace LeadEF

/-- The depth of a convex combination. -/
lemma dep_combo (k : Fin 2) (σ c : ℝ) {x y : Rd 2} {a b : ℝ} (hab : a + b = 1) :
    dep k σ c (a • x + b • y) = a * dep k σ c x + b * dep k σ c y := by
  unfold dep
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (σ * c) * hab

lemma convex_dep_le (k : Fin 2) (σ c D : ℝ) : Convex ℝ {x : Rd 2 | dep k σ c x ≤ D} := by
  intro x hx y hy a b ha hb hab
  change dep k σ c x ≤ D at hx
  change dep k σ c y ≤ D at hy
  change dep k σ c (a • x + b • y) ≤ D
  rw [dep_combo k σ c hab]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : D = a * D + b * D := by rw [← add_mul, hab, one_mul]
  linarith

/-- A point of a closed thickening of a compact set is within the radius of one of its points. -/
lemma exists_dist_le_of_mem_cthickening' {K : Set (Rd 2)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 ≤ δ)
    {z : Rd 2} (hz : z ∈ cthickening δ K) : ∃ x ∈ K, dist z x ≤ δ := by
  rw [hK.cthickening_eq_biUnion_closedBall hδ] at hz
  simp only [mem_iUnion, mem_closedBall, exists_prop] at hz
  exact hz


/-- **Lead 1, rook part** (packet (f); RB-LEAD2.md §2.5, obstacle of §2.8).

Inputs:
* lead 0's rook part `z₀` (lattice `H`, rook path, `z₀ 0 = w₀`, `z₀ 1 = run₀ 1`, depth `≥ H` after `z₀ 0`) with
  split index `i₀` and the far/near properties of `exists_lead0` (domain `Ω₀`, threshold `ρT`);
* constants `0 < h`, `2h < δ₀`, `2δ₀ < H`, `0 ≤ ρ`, `ρ + H + δ₀ ≤ ρT`, `ρT + 2H + δ₀ < Cl = clr A α β U`;
* lead 1's stub: coordinate `k₁`, sign `σ₁`, corner `w₁` on `Λ₁ = g₁ + hℤ²`, run `run₁ 0 = w₁, …, run₁ J₁ = e₁`;
* the endpoints: `g₁` within `Cl - 2H - δ₀` of `γ 1`; `g₁` and `e₁` at distance `≥ U` from `γ[0, 1 - t₀]`;
  `e₁` far from lead 0's far part (`> 2H + δ₀` from `Ω₀`, `> δ₀` from lead 0's run);
* the frame domain `Ω₁` (open, convex, bounded): depth `> 2h` for lead 1, depth `> D` for lead 0; containing the
  `Cl`-neighbourhood of the arc, the `(2H + δ₀)`-neighbourhood of `Ω₀`, the `δ₀`-balls around lead 0's run points of
  depth `≥ H`, the points of depth `> D` of the first stadium `cthickening δ₀ [w₀, run₀ 1]`, and `e₁`.

Result: a rook path `z 0 = w₁, …, z n = g₁` on `Λ₁` (distinct vertices), `z 1 = run₁ 1`, depth `≥ h` after `z 0`,
every vertex a run vertex or within `2h` of `Ω₁`, and every edge point either on a run edge or within `2h` of `Ω₁`,
at distance `> ρ - 2h` from `γ[0, 1 - t₀]`, `> δ₀ - 2h` from every edge of `z₀`, and of lead-0 depth `> D - 2h`. -/
theorem exists_lead1 {A α β : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1) {γ : ℝ → Rd 2} (hγ : ArcModuli γ A α β) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀' : t₀ ≤ 1 / 6) {U : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    -- lead 0
    {H ρT : ℝ} (hH : 0 < H) {g₀ : Rd 2} {n₀ i₀ : ℕ} {z₀ : ℕ → Rd 2} (hz₀ : IsRookPath H g₀ z₀ n₀)
    (hi₀ : i₀ ≤ n₀) {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w₀ : Rd 2} (hz₀0 : z₀ 0 = w₀)
    {J₀ : ℕ} {run₀ : ℕ → Rd 2} (hz₀1 : z₀ 1 = run₀ 1)
    (hz₀dep : ∀ j, 1 ≤ j → j ≤ n₀ → H ≤ dep k σ (w₀ k) (z₀ j)) {Ω₀ : Set (Rd 2)}
    (hfar : ∀ j < i₀, ∀ x ∈ segment ℝ (z₀ j) (z₀ (j + 1)),
        ((∃ i' < J₀, x ∈ segment ℝ (run₀ i') (run₀ (i' + 1))) ∨ ∃ q ∈ Ω₀, dist x q ≤ 2 * H) ∧
        (∀ s ∈ Icc (0 : ℝ) (1 - t₀), ρT - H < dist x (γ s)) ∧
        (∀ s ∈ Icc (t₀ / 2) 1, clr A α β U - 2 * H < dist x (γ s)))
    (hnear : ∀ j, i₀ ≤ j → j < n₀ → ∀ x ∈ segment ℝ (z₀ j) (z₀ (j + 1)),
        ∃ s ∈ Icc (0 : ℝ) (t₀ / 2), dist x (γ s) ≤ ρT + 2 * H)
    -- constants
    {h δ₀ ρ D : ℝ} (hh : 0 < h) (hδh : 2 * h < δ₀) (hδH : 2 * δ₀ < H) (hρ0 : 0 ≤ ρ)
    (hρ : ρ + H + δ₀ ≤ ρT) (hρCl : ρT + 2 * H + δ₀ < clr A α β U)
    -- lead 1's stub
    {k₁ : Fin 2} {σ₁ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) {w₁ g₁ : Rd 2} (hw₁ : OnGrid h g₁ w₁) {J₁ : ℕ}
    (hJ₁ : 1 ≤ J₁) {run₁ : ℕ → Rd 2} (hrun₁0 : run₁ 0 = w₁)
    (hrun₁adj : ∀ j < J₁, RookAdj h (run₁ j) (run₁ (j + 1)))
    (hrun₁dep : ∀ j ≤ J₁, dep k₁ σ₁ (w₁ k₁) (run₁ j) = j * h)
    -- endpoints
    (hg₁γ : dist g₁ (γ 1) + 2 * H + δ₀ < clr A α β U)
    (hg₁far : ∀ t ∈ Icc (0 : ℝ) (1 - t₀), U ≤ dist g₁ (γ t))
    (he₁far : ∀ t ∈ Icc (0 : ℝ) (1 - t₀), U ≤ dist (run₁ J₁) (γ t))
    (he₁Ω₀ : ∀ q ∈ Ω₀, 2 * H + δ₀ < dist (run₁ J₁) q)
    (he₁run₀ : ∀ i' < J₀, ∀ y ∈ segment ℝ (run₀ i') (run₀ (i' + 1)), δ₀ < dist (run₁ J₁) y)
    -- the frame domain
    {Ω₁ : Set (Rd 2)} (hΩ₁o : IsOpen Ω₁) (hΩ₁c : Convex ℝ Ω₁) {c : Rd 2} {R : ℝ}
    (hΩ₁b : Ω₁ ⊆ ball c R) (hΩ₁dep₁ : ∀ x ∈ Ω₁, 2 * h < dep k₁ σ₁ (w₁ k₁) x)
    (hΩ₁dep₀ : ∀ x ∈ Ω₁, D < dep k σ (w₀ k) x)
    (hΩ₁γ : ∀ x, (∃ t ∈ Icc (0 : ℝ) 1, dist x (γ t) ≤ clr A α β U) → x ∈ Ω₁)
    (hΩ₁Ω₀ : ∀ x, (∃ q ∈ Ω₀, dist x q ≤ 2 * H + δ₀) → x ∈ Ω₁)
    (hΩ₁run₀ : ∀ i' < J₀, ∀ y ∈ segment ℝ (run₀ i') (run₀ (i' + 1)), H ≤ dep k σ (w₀ k) y →
      closedBall y δ₀ ⊆ Ω₁)
    (hΩ₁first : ∀ x ∈ cthickening δ₀ (segment ℝ w₀ (run₀ 1)), D < dep k σ (w₀ k) x → x ∈ Ω₁)
    (he₁Ω₁ : run₁ J₁ ∈ Ω₁) :
    ∃ (n : ℕ) (z : ℕ → Rd 2), z 0 = w₁ ∧ z n = g₁ ∧ IsRookPath h g₁ z n ∧ 1 ≤ n ∧
      z 1 = run₁ 1 ∧
      (∀ j, 1 ≤ j → j ≤ n → h ≤ dep k₁ σ₁ (w₁ k₁) (z j)) ∧
      (∀ j ≤ n, (∃ i' ≤ J₁, z j = run₁ i') ∨ ∃ q ∈ Ω₁, dist (z j) q ≤ 2 * h) ∧
      (∀ j < n, ∀ x ∈ segment ℝ (z j) (z (j + 1)),
        (∃ i' < J₁, x ∈ segment ℝ (run₁ i') (run₁ (i' + 1))) ∨
        ((∃ q ∈ Ω₁, dist x q ≤ 2 * h) ∧
          (∀ t ∈ Icc (0 : ℝ) (1 - t₀), ρ - 2 * h < dist x (γ t)) ∧
          (∀ j' < n₀, ∀ x' ∈ segment ℝ (z₀ j') (z₀ (j' + 1)), δ₀ - 2 * h < dist x x') ∧
          D - 2 * h < dep k σ (w₀ k) x)) := by
  classical
  set Cl := clr A α β U with hCl
  have hA0 : 0 < A := by linarith
  have hδ0 : 0 ≤ δ₀ := by linarith
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn hα
  have h1I : (1 : ℝ) ∈ Icc (t₀ / 2) 1 := ⟨by linarith, le_rfl⟩
  set e₁ := run₁ J₁ with he₁
  -- the sets
  set Γ := γ '' Icc (0 : ℝ) (1 - t₀) with hΓ
  have hΓc : IsCompact Γ :=
    isCompact_Icc.image_of_continuousOn (hγc.mono (Icc_subset_Icc le_rfl (by linarith)))
  set stad : ℕ → Set (Rd 2) := fun j => cthickening δ₀ (segment ℝ (z₀ j) (z₀ (j + 1))) with hstad
  set B := polyTube δ₀ z₀ i₀ with hB
  set An := ⋃ j ∈ Finset.Ico i₀ n₀, stad j with hAn
  set A' := cthickening ρ Γ ∪ An with hA'
  set F := closedBall c R \ Ω₁ with hF
  have hBc : IsCompact B := isCompact_polyTube δ₀ z₀ i₀
  have hAc : IsCompact A' :=
    hΓc.cthickening.union ((Finset.Ico i₀ n₀).isCompact_biUnion fun _ _ => isCompact_stadium _ _ _)
  have hFc : IsCompact F := (isCompact_closedBall c R).diff hΩ₁o
  have hmemB : ∀ p, p ∈ B ↔ ∃ j < i₀, p ∈ stad j := by
    intro p
    simp only [hB, polyTube, mem_iUnion, Finset.mem_range, exists_prop, hstad]
  have hmemAn : ∀ p, p ∈ An ↔ ∃ j, i₀ ≤ j ∧ j < n₀ ∧ p ∈ stad j := by
    intro p
    simp only [hAn, mem_iUnion, Finset.mem_Ico, exists_prop, and_assoc]
  -- stadium points
  have hstadpt : ∀ j p, p ∈ stad j → ∃ x ∈ segment ℝ (z₀ j) (z₀ (j + 1)), dist p x ≤ δ₀ :=
    fun j p hp => exists_dist_le_of_mem_stadium hδ0 hp
  -- non-consecutive stadiums of `z₀` are disjoint
  have hsepst : ∀ j j', j + 2 ≤ j' → j' < n₀ → ∀ p, p ∈ stad j → p ∈ stad j' → False := by
    intro j j' hjj' hj' p hp hp'
    obtain ⟨x, hx, hpx⟩ := hstadpt j p hp
    obtain ⟨x', hx', hpx'⟩ := hstadpt j' p hp'
    have h1 := hz₀.le_dist hH hjj' hj' hx hx'
    have h2 := dist_triangle_left x x' p
    linarith
  -- far stadium points
  have hfarpt : ∀ j < i₀, ∀ p ∈ stad j, (∀ s ∈ Icc (0 : ℝ) (1 - t₀), ρ < dist p (γ s)) ∧
      (∀ s ∈ Icc (t₀ / 2) 1, Cl - 2 * H - δ₀ < dist p (γ s)) := by
    intro j hj p hp
    obtain ⟨x, hx, hpx⟩ := hstadpt j p hp
    obtain ⟨-, hf2, hf3⟩ := hfar j hj x hx
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have := hf2 s hs
      have := dist_triangle x p (γ s)
      rw [dist_comm] at hpx
      linarith
    · have := hf3 s hs
      have := dist_triangle x p (γ s)
      rw [dist_comm] at hpx
      linarith
  -- points of `A'` are `Cl`-close to `γ[0, 1 - t₀]`
  have hAnear : ∀ p ∈ A', ∃ t ∈ Icc (0 : ℝ) (1 - t₀), dist p (γ t) < Cl := by
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨y, hy, hpy⟩ := exists_dist_le_of_mem_cthickening' hΓc hρ0 hp
      obtain ⟨t, ht, rfl⟩ := hy
      exact ⟨t, ht, by linarith⟩
    · obtain ⟨j, hj1, hj2, hpj⟩ := (hmemAn p).1 hp
      obtain ⟨x, hx, hpx⟩ := hstadpt j p hpj
      obtain ⟨s, hs, hxs⟩ := hnear j hj1 hj2 x hx
      refine ⟨s, ⟨hs.1, by linarith [hs.2]⟩, ?_⟩
      linarith [dist_triangle p x (γ s)]
  have hAΩ₁ : A' ⊆ Ω₁ := by
    intro p hp
    obtain ⟨t, ht, hpt⟩ := hAnear p hp
    exact hΩ₁γ p ⟨t, ⟨ht.1, by linarith [ht.2]⟩, hpt.le⟩
  -- far stadiums after the first lie in `Ω₁`
  have hstadΩ₁ : ∀ j, 1 ≤ j → j < i₀ → stad j ⊆ Ω₁ := by
    intro j hj1 hj p hp
    obtain ⟨x, hx, hpx⟩ := hstadpt j p hp
    rcases (hfar j hj x hx).1 with ⟨i', hi', hxr⟩ | ⟨q, hq, hxq⟩
    · have hdx : H ≤ dep k σ (w₀ k) x :=
        le_dep_of_mem_segment hx (hz₀dep j hj1 (by omega)) (hz₀dep (j + 1) (by omega) (by omega))
      exact hΩ₁run₀ i' hi' x hxr hdx (mem_closedBall.2 hpx)
    · exact hΩ₁Ω₀ p ⟨q, hq, by linarith [dist_triangle p x q]⟩
  -- the endpoints
  have hg₁Ω₁ : g₁ ∈ Ω₁ := hΩ₁γ g₁ ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith [dist_nonneg (x := g₁) (y := γ 1)]⟩
  have hg₁B : g₁ ∉ B := by
    intro hgB
    obtain ⟨j, hj, hgj⟩ := (hmemB g₁).1 hgB
    have := (hfarpt j hj g₁ hgj).2 1 h1I
    linarith
  have he₁B : e₁ ∉ B := by
    intro heB
    obtain ⟨j, hj, hej⟩ := (hmemB e₁).1 heB
    obtain ⟨x, hx, hex⟩ := hstadpt j e₁ hej
    rcases (hfar j hj x hx).1 with ⟨i', hi', hxr⟩ | ⟨q, hq, hxq⟩
    · have := he₁run₀ i' hi' x hxr
      linarith
    · have := he₁Ω₀ q hq
      linarith [dist_triangle e₁ x q]
  -- Step 1: joined off `B` (thin tube) and off `F` (inside `Ω₁`), Janiszewski
  have hjB : JoinedIn Bᶜ g₁ e₁ := by
    refine joinedIn_compl_polyTube hδ0 z₀ i₀ (fun j j' hjj' hj' x hx x' hx' => ?_) hg₁B he₁B
    have := hz₀.le_dist hH hjj' (by omega) hx hx'
    linarith
  have hjF : JoinedIn Fᶜ g₁ e₁ :=
    joinedIn_of_segment_subset fun p hp hpF => hpF.2 (hΩ₁c.segment_subset hg₁Ω₁ he₁Ω₁ hp)
  have hBF : IsPreconnected (B ∩ F) := by
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · have : B = ∅ := by
        ext p; simp only [mem_empty_iff_false, iff_false]
        intro hp; obtain ⟨j, hj, -⟩ := (hmemB p).1 hp; omega
      rw [this, empty_inter]; exact isPreconnected_empty
    · have heq : B ∩ F = stad 0 ∩ closedBall c R ∩ {p | dep k σ (w₀ k) p ≤ D} := by
        ext p
        constructor
        · rintro ⟨hpB, hpF1, hpF2⟩
          obtain ⟨j, hj, hpj⟩ := (hmemB p).1 hpB
          rcases Nat.eq_zero_or_pos j with hj0 | hjpos
          · subst hj0
            refine ⟨⟨hpj, hpF1⟩, ?_⟩
            show dep k σ (w₀ k) p ≤ D
            by_contra hgt
            push Not at hgt
            have hp0 : p ∈ cthickening δ₀ (segment ℝ w₀ (run₀ 1)) := by
              simpa [hstad, hz₀0, hz₀1] using hpj
            exact hpF2 (hΩ₁first p hp0 hgt)
          · exact absurd (hstadΩ₁ j hjpos hj hpj) hpF2
        · rintro ⟨⟨hp0, hpc⟩, hpd⟩
          refine ⟨(hmemB p).2 ⟨0, hpos, hp0⟩, hpc, fun hpΩ => ?_⟩
          have := hΩ₁dep₀ p hpΩ
          change dep k σ (w₀ k) p ≤ D at hpd
          linarith
      rw [heq]
      exact ((((convex_segment _ _).cthickening δ₀).inter (convex_closedBall c R)).inter
        (convex_dep_le k σ (w₀ k) D)).isPreconnected
  have hjBF : JoinedIn (B ∪ F)ᶜ g₁ e₁ := janiszewski_two hBc hFc hBF hjB hjF
  -- Step 2: joined off `A'` (planar Lemma 4.1′ for `γ[0, 1 - t₀]`), Janiszewski
  have hγ'' := (arcModuli_truncate hγ hA0.le hα ht₀ (by linarith)).2
  have hmem2 : ∀ ς ∈ Icc (0 : ℝ) 1, ς * (1 - t₀) ∈ Icc (0 : ℝ) (1 - t₀) := fun ς hς =>
    ⟨by nlinarith [hς.1], by nlinarith [hς.2]⟩
  have hjL := lemma41_clearance_explicit_two (by linarith : (1 : ℝ) ≤ 2 * A) hα hα1 hβ hβ1 hγ''
    isOpen_univ convex_univ (b₀ := 2 * U) (fun _ _ => subset_univ _) hU hU1 (by linarith)
    (mem_univ g₁) (mem_univ e₁) (fun ς hς => hg₁far _ (hmem2 ς hς))
    (fun ς hς => he₁far _ (hmem2 ς hς))
  have hjA : JoinedIn A'ᶜ g₁ e₁ := by
    refine hjL.mono fun p hp hpA => ?_
    obtain ⟨t, ht, hpt⟩ := hAnear p hpA
    have h1t : (0 : ℝ) < 1 - t₀ := by linarith
    have hς : t / (1 - t₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 h1t.le, (div_le_one h1t).2 ht.2⟩
    have := hp.2 _ hς
    have e3 : t / (1 - t₀) * (1 - t₀) = t := div_mul_cancel₀ _ h1t.ne'
    simp only [e3] at this
    rw [show clearanceConst (2 * A) α β * U ^ ((α * β) ^ 2)⁻¹ = Cl from rfl] at this
    linarith
  have hABF : IsPreconnected (A' ∩ (B ∪ F)) := by
    have hsub : ∀ p ∈ A' ∩ (B ∪ F), 1 ≤ i₀ ∧ i₀ < n₀ ∧ p ∈ stad (i₀ - 1) ∩ stad i₀ := by
      rintro p ⟨hpA, hpBF⟩
      have hpB : p ∈ B := by
        rcases hpBF with h | h
        · exact h
        · exact absurd (hAΩ₁ hpA) h.2
      obtain ⟨j', hj', hpj'⟩ := (hmemB p).1 hpB
      rcases hpA with hpc | hpn
      · exfalso
        obtain ⟨y, hy, hpy⟩ := exists_dist_le_of_mem_cthickening' hΓc hρ0 hpc
        obtain ⟨t, ht, rfl⟩ := hy
        have := (hfarpt j' hj' p hpj').1 t ht
        linarith
      · obtain ⟨j, hj1, hj2, hpj⟩ := (hmemAn p).1 hpn
        by_cases hjj : j' + 2 ≤ j
        · exact (hsepst j' j hjj hj2 p hpj' hpj).elim
        · have hj'eq : j' = i₀ - 1 := by omega
          have hjeq : j = i₀ := by omega
          subst hjeq
          exact ⟨by omega, hj2, by rw [← hj'eq]; exact hpj', hpj⟩
    by_cases hcase : 1 ≤ i₀ ∧ i₀ < n₀
    · have heq : A' ∩ (B ∪ F) = stad (i₀ - 1) ∩ stad i₀ := by
        apply Subset.antisymm
        · intro p hp; exact (hsub p hp).2.2
        · rintro p ⟨hp1, hp2⟩
          refine ⟨Or.inr ((hmemAn p).2 ⟨i₀, le_rfl, hcase.2, hp2⟩), Or.inl ?_⟩
          exact (hmemB p).2 ⟨i₀ - 1, by omega, hp1⟩
      rw [heq]
      exact (((convex_segment _ _).cthickening δ₀).inter
        ((convex_segment _ _).cthickening δ₀)).isPreconnected
    · have heq : A' ∩ (B ∪ F) = ∅ := by
        ext p
        simp only [mem_empty_iff_false, iff_false]
        intro hp
        obtain ⟨h1, h2, -⟩ := hsub p hp
        exact hcase ⟨h1, h2⟩
      rw [heq]; exact isPreconnected_empty
  have hjall : JoinedIn (A' ∪ (B ∪ F))ᶜ g₁ e₁ := janiszewski_two hAc (hBc.union hFc) hABF hjA hjBF
  -- Step 3: the guide path stays in `Ω₁` and avoids `A' ∪ B`
  set Pg := hjall.somePath with hPg
  have hPgavoid : ∀ t, Pg t ∉ A' ∪ (B ∪ F) := fun t => hjall.somePath_mem t
  have hPgΩ₁ : ∀ t, Pg t ∈ Ω₁ := by
    have hsub : range Pg ⊆ Ω₁ ∪ (closedBall c R)ᶜ := by
      rintro p ⟨t, rfl⟩
      by_cases hpΩ : Pg t ∈ Ω₁
      · exact Or.inl hpΩ
      · right; intro hpc
        exact hPgavoid t (Or.inr (Or.inr ⟨hpc, hpΩ⟩))
    have hdisj : Disjoint Ω₁ (closedBall c R)ᶜ :=
      Set.disjoint_left.2 fun p hp hpc => hpc (ball_subset_closedBall (hΩ₁b hp))
    have hne : (range Pg ∩ Ω₁).Nonempty := ⟨Pg 0, mem_range_self 0, by rw [Path.source]; exact hg₁Ω₁⟩
    have := (isConnected_range Pg.continuous).isPreconnected.subset_left_of_subset_union hΩ₁o
      isClosed_closedBall.isOpen_compl hdisj hsub hne
    exact fun t => this (mem_range_self t)
  -- properties of points near the guide
  have hguide : ∀ t, (∀ s ∈ Icc (0 : ℝ) (1 - t₀), ρ < dist (Pg t) (γ s)) ∧
      (∀ j' < n₀, ∀ x' ∈ segment ℝ (z₀ j') (z₀ (j' + 1)), δ₀ < dist (Pg t) x') := by
    intro t
    refine ⟨fun s hs => ?_, fun j' hj' x' hx' => ?_⟩
    · by_contra hle
      push Not at hle
      exact hPgavoid t (Or.inl (Or.inl (mem_cthickening_of_dist_le _ (γ s) ρ Γ
        (mem_image_of_mem γ hs) hle)))
    · by_contra hle
      push Not at hle
      have hst : Pg t ∈ stad j' := mem_cthickening_of_dist_le _ x' δ₀ _ hx' hle
      by_cases hj'i : j' < i₀
      · exact hPgavoid t (Or.inr (Or.inl ((hmemB _).2 ⟨j', hj'i, hst⟩)))
      · exact hPgavoid t (Or.inl (Or.inr ((hmemAn _).2 ⟨j', by omega, hj', hst⟩)))
  -- Step 4: discretize the reversed guide on `Λ₁`, after lead 1's run
  have hrun₁grid := onGrid_run_of_adj hw₁ hrun₁0 hrun₁adj
  have hgg : OnGrid h g₁ g₁ := ⟨fun _ => 0, fun i => by simp⟩
  obtain ⟨M, W, hW0, hWM, hWg, hWstep, hWedge, hWvert⟩ := exists_rook_walk hh g₁ Pg.symm
  rw [snap_eq_self hh (hrun₁grid J₁ le_rfl)] at hW0
  rw [snap_eq_self hh hgg] at hWM
  have hsymm : ∀ t, ∃ t', Pg.symm t = Pg t' := fun t => ⟨unitInterval.symm t, rfl⟩
  set P1 : Rd 2 → Rd 2 → Prop := fun a b => ∀ x ∈ segment ℝ a b,
      (∃ i' < J₁, x ∈ segment ℝ (run₁ i') (run₁ (i' + 1))) ∨
      ((∃ q ∈ Ω₁, dist x q ≤ 2 * h) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 - t₀), ρ - 2 * h < dist x (γ t)) ∧
        (∀ j' < n₀, ∀ x' ∈ segment ℝ (z₀ j') (z₀ (j' + 1)), δ₀ - 2 * h < dist x x') ∧
        D - 2 * h < dep k σ (w₀ k) x) with hP1
  set Rs : Rd 2 → Rd 2 → Prop := fun a b => (a = b ∨ RookAdj h a b) ∧ P1 a b with hRs
  have hrunR : ∀ j < J₁, Rs (run₁ j) (run₁ (j + 1)) := fun j hj =>
    ⟨Or.inr (hrun₁adj j hj), fun x hx => Or.inl ⟨j, hj, hx⟩⟩
  have hWR : ∀ j < M, Rs (W j) (W (j + 1)) := by
    intro j hj
    refine ⟨hWstep j hj, fun x hx => Or.inr ?_⟩
    obtain ⟨t, ht⟩ := hWedge j hj x hx
    obtain ⟨t', ht'⟩ := hsymm t
    rw [ht'] at ht
    obtain ⟨hg1, hg2⟩ := hguide t'
    refine ⟨⟨Pg t', hPgΩ₁ t', ht⟩, fun s hs => ?_, fun j' hj' x' hx' => ?_, ?_⟩
    · have := hg1 s hs
      linarith [dist_triangle (Pg t') x (γ s), dist_comm x (Pg t')]
    · have := hg2 j' hj' x' hx'
      linarith [dist_triangle (Pg t') x x', dist_comm x (Pg t')]
    · have := dep_le_of_dist_le (k := k) hσ (w₀ k) ht
      have := hΩ₁dep₀ _ (hPgΩ₁ t')
      linarith
  have hrunW : run₁ J₁ = W 0 := hW0.symm
  have hFWR := wcat_step Rs hrunW hrunR hWR
  have hFW0 : wcat run₁ W J₁ 0 = w₁ := by rw [wcat_of_le (Nat.zero_le _), hrun₁0]
  have hFWend : wcat run₁ W J₁ (J₁ + M) = g₁ := by
    rw [wcat_of_ge hrunW (by omega), show J₁ + M - J₁ = M by omega, hWM]
  obtain ⟨n, z, hz0, hzn, hzrook, hzmem, hzP⟩ := exists_rookPath_of_walk_pred hh
    (by rw [hFW0]; exact hw₁) (fun j hj => (hFWR j hj).1) P1 (fun j hj => (hFWR j hj).2)
  rw [hFW0] at hz0
  rw [hFWend] at hzn
  -- vertices
  have hvert : ∀ m ≤ n, z m = w₁ ∨ (0 < dep k₁ σ₁ (w₁ k₁) (z m) ∧
      ((∃ i' ≤ J₁, z m = run₁ i') ∨ ∃ q ∈ Ω₁, dist (z m) q ≤ 2 * h)) := by
    intro m hm
    obtain ⟨j', hj', hzj'⟩ := hzmem m hm
    rcases wcat_mem (M' := M) hrunW hj' with ⟨i', hi', he⟩ | ⟨i', hi', he⟩
    · rw [hzj', he]
      rcases Nat.eq_zero_or_pos i' with h0 | hpos
      · left; rw [h0, hrun₁0]
      · right
        refine ⟨?_, Or.inl ⟨i', hi', rfl⟩⟩
        rw [hrun₁dep i' hi']
        have : (0 : ℝ) < i' := by exact_mod_cast hpos
        positivity
    · rw [hzj', he]
      right
      obtain ⟨t, ht⟩ := hWvert i' hi'
      obtain ⟨t', ht'⟩ := hsymm t
      rw [ht'] at ht
      have := dep_le_of_dist_le (k := k₁) hσ₁ (w₁ k₁) ht
      have := hΩ₁dep₁ _ (hPgΩ₁ t')
      exact ⟨by linarith, Or.inr ⟨Pg t', hPgΩ₁ t', ht⟩⟩
  have hdeph : ∀ m, 1 ≤ m → m ≤ n → h ≤ dep k₁ σ₁ (w₁ k₁) (z m) := by
    intro m hm1 hmn
    rcases hvert m hmn with hzw | ⟨hpos, -⟩
    · exfalso
      have := hzrook.inj m hmn 0 (Nat.zero_le _) (by rw [hzw, hz0])
      omega
    · exact le_dep_of_pos hh hw₁ (hzrook.onGrid m hmn) hσ₁ hpos
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hgw : g₁ = w₁ := by rw [← hzn, hn0, hz0]
    have h1 := hΩ₁dep₁ g₁ hg₁Ω₁
    rw [hgw] at h1
    unfold dep at h1
    simp at h1
    linarith
  refine ⟨n, z, hz0, hzn, hzrook, hn1, ?_, hdeph, ?_, fun j hj x hx => hzP j hj x hx⟩
  · have h1 := hzrook.adj 0 hn1
    rw [hz0] at h1
    have h2 := hrun₁adj 0 hJ₁
    rw [hrun₁0] at h2
    refine eq_of_rookAdj_dep hh h1 h2 hσ₁ (hdeph 1 le_rfl hn1) ?_
    rw [hrun₁dep 1 hJ₁]; simp
  · intro m hm
    rcases hvert m hm with hzw | ⟨-, hzr⟩
    · exact Or.inl ⟨0, Nat.zero_le _, by rw [hzw, hrun₁0]⟩
    · exact hzr

/-! ### Instantiation with the stubs of packet (d): `LeadChainsInput` -/

lemma dep_w2_eq (S : Stub) (x : Rd 2) : dep S.k S.σ (S.w2 S.k) x = S.depth x := by
  rw [dep, Stub.w2_k]; rfl

lemma depth_eq_inward (S : Stub) (m x : Rd 2) :
    S.depth x = S.σ * (x S.k - m S.k) - S.σ * (S.w1 S.k - m S.k) := by
  unfold Stub.depth; ring

lemma depth_sub_le {S : Stub} (hS : S.Valid) (x y : Rd 2) : |S.depth x - S.depth y| ≤ dist x y := by
  rw [← dep_w2_eq, ← dep_w2_eq]; exact dep_sub_le hS.sign _ x y

lemma inward_sub_le {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m x y : Rd 2) :
    |σ * (x k - m k) - σ * (y k - m k)| ≤ dist x y := by
  have e : σ * (x k - m k) - σ * (y k - m k) = σ * (x k - y k) := by ring
  rw [e, abs_sign_mul hσ]; exact abs_sub_coord_le_dist x y k

/-- A point of inward coordinate `≥ -b` has depth `> L/2 - b - 2r - η`. -/
lemma lt_depth_of_ge {S : Stub} {m : Rd 2} {L : ℝ} (hP : S.PortHyp m L) {x : Rd 2} {b : ℝ}
    (hx : -b ≤ S.σ * (x S.k - m S.k)) : L / 2 - b - 2 * S.r - S.η < S.depth x := by
  rw [depth_eq_inward S m]
  have := (Stub.inward_w1 hP).2
  linarith

lemma inward_bounds_of_dist {S : Stub} (hS : S.Valid) {m x : Rd 2} {b : ℝ} (hx : dist x m ≤ b) :
    -b ≤ S.σ * (x S.k - m S.k) ∧ S.σ * (x S.k - m S.k) ≤ b := by
  have h1 := abs_sub_coord_le_dist x m S.k
  have h2 : |S.σ * (x S.k - m S.k)| = |x S.k - m S.k| := abs_sign_mul hS.sign _
  exact abs_le.1 (by linarith)

lemma abs_coord_sub_le_add_dist (x y m : Rd 2) (i : Fin 2) :
    |x i - m i| ≤ |y i - m i| + dist x y := by
  have h1 := abs_sub_coord_le_dist x y i
  have h2 := abs_sub_le (x i) (y i) (m i)
  linarith

/-- The `k`-coordinate of a point from its depth and its inward coordinate. -/
lemma abs_k_le {S : Stub} {m : Rd 2} {L : ℝ} (hP : S.PortHyp m L) {x : Rd 2} {d e : ℝ}
    (hd : d ≤ S.depth x) (he : S.σ * (x S.k - m S.k) ≤ e) (heL : e ≤ L - 2 * S.r - d) :
    |x S.k - m S.k| ≤ L - 2 * S.r - d := by
  rw [← abs_sign_mul hP.valid.sign, abs_le]
  rw [depth_eq_inward S m] at hd
  have := (Stub.inward_w1 hP).1
  constructor <;> linarith

lemma abs_oc_w2_le {S : Stub} {m : Rd 2} {L : ℝ} (hP : S.PortHyp m L) :
    |S.w2 (oc S.k) - m (oc S.k)| ≤ 3 * L / 4 + 2 * S.η := by
  have h1 := Stub.w2_oc_ge hP.valid
  have h2 := Stub.w2_oc_lt hP.valid
  have h3 := abs_le.1 hP.oc_p
  have hη := hP.valid.η_pos
  rw [abs_le]; constructor <;> linarith [h3.1, h3.2]

lemma run_edge_oc {S : Stub} {j : ℕ} {y : Rd 2} (hy : y ∈ segment ℝ (S.run j) (S.run (j + 1))) :
    y (oc S.k) = S.w2 (oc S.k) := by
  rw [coord_eq_of_mem_segment (oc S.k) (by rw [Stub.run_oc, Stub.run_oc]) hy, Stub.run_oc]

lemma run_edge_inward {S : Stub} {m : Rd 2} {L : ℝ} (hP : S.PortHyp m L) {J : ℕ}
    (hsmall : 2 * S.r + (J + 2) * S.η ≤ L / 4) {j : ℕ} (hj : j < J) {y : Rd 2}
    (hy : y ∈ segment ℝ (S.run j) (S.run (j + 1))) : S.σ * (y S.k - m S.k) ≤ -(L / 4) :=
  Stub.inward_le_of_mem_segment hy (Stub.inward_run_le hP hsmall hj.le)
    (Stub.inward_run_le hP hsmall (Nat.succ_le_of_lt hj))

lemma run_edge_depth_le {S : Stub} (hS : S.Valid) {j : ℕ} {y : Rd 2}
    (hy : y ∈ segment ℝ (S.run j) (S.run (j + 1))) : S.depth y ≤ (j + 1) * S.η := by
  have hη := hS.η_pos
  apply Stub.depth_le_of_mem_segment hy
  · rw [Stub.depth_run hS]; nlinarith
  · rw [Stub.depth_run hS]; push_cast; exact le_rfl

lemma le_dist_of_sides {k : Fin 2} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {m x y : Rd 2} {a b : ℝ}
    (hx : a ≤ σ * (x k - m k)) (hy : σ * (y k - m k) ≤ b) : a - b ≤ dist x y := by
  have h1 := inward_sub_le (k := k) hσ m x y
  have h2 := le_abs_self (σ * (x k - m k) - σ * (y k - m k))
  linarith

/-- The open convex box domain `{|x_i - m_i| < a, depth_S > c, depth_S' > c'}`. -/
def frameDom (m : Rd 2) (a : ℝ) (S S' : Stub) (c c' : ℝ) : Set (Rd 2) :=
  {x | (∀ i, |x i - m i| < a) ∧ c < S.depth x ∧ c' < S'.depth x}

lemma isOpen_frameDom (m : Rd 2) (a : ℝ) (S S' : Stub) (c c' : ℝ) :
    IsOpen (frameDom m a S S' c c') := by
  have e : frameDom m a S S' c c' =
      (⋂ i, {x : Rd 2 | |x i - m i| < a}) ∩ ({x | c < S.depth x} ∩ {x | c' < S'.depth x}) := by
    ext x; simp [frameDom]
  rw [e]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_const Stub.continuous_depth).inter
      (isOpen_lt continuous_const Stub.continuous_depth))

lemma convex_frameDom (m : Rd 2) (a : ℝ) (S S' : Stub) (c c' : ℝ) :
    Convex ℝ (frameDom m a S S' c c') := by
  rw [convex_iff_forall_pos]
  rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ s t hs ht hst
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have e : (s • x + t • y) i - m i = s * (x i - m i) + t * (y i - m i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : t = 1 - s := by linarith
      subst this; ring
    rw [e]
    calc |s * (x i - m i) + t * (y i - m i)| ≤ |s * (x i - m i)| + |t * (y i - m i)| := abs_add_le _ _
      _ = s * |x i - m i| + t * |y i - m i| := by rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos ht]
      _ < s * a + t * a :=
          add_lt_add (mul_lt_mul_of_pos_left (hx1 i) hs) (mul_lt_mul_of_pos_left (hy1 i) ht)
      _ = a := by rw [← add_mul, hst, one_mul]
  · rw [Stub.depth_combo hst]
    have e : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hx2 hs, mul_lt_mul_of_pos_left hy2 ht]
  · rw [Stub.depth_combo hst]
    have e : s * c' + t * c' = c' := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hx3 hs, mul_lt_mul_of_pos_left hy3 ht]

lemma frameDom_subset_ball {m : Rd 2} {a : ℝ} (ha : 0 ≤ a) {S S' : Stub} {c c' : ℝ} :
    frameDom m a S S' c c' ⊆ ball m (2 * a + 1) := by
  intro x hx
  rw [mem_ball]
  have h1 := dist_le_of_coord_le ha (fun i => (hx.1 i).le)
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-- The tip `γ 1` is at distance `≥ 2U` from `γ[0, 1 - t₀]` when `U ≤ (t₀/(2A))^{1/β}`. -/
lemma two_mul_le_dist_one {A α β : ℝ} (hA : 1 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) {γ : ℝ → Rd 2}
    (hγ : ArcModuli γ A α β) {t₀ U : ℝ} (ht₀ : 0 < t₀) (hUt : U ≤ (t₀ / (2 * A)) ^ β⁻¹) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 - t₀)) : 2 * U ≤ dist (γ 1) (γ t) := by
  have hA0 : 0 < A := by linarith
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have h1 := arcModuli_le_norm_sub hγ hA0 hβ h1I htI
  rw [← dist_eq_norm] at h1
  have hb : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).2 hβ1
  have h2 : (t₀ / A) ^ β⁻¹ ≤ (|1 - t| / A) ^ β⁻¹ := by
    apply Real.rpow_le_rpow (by positivity) _ (inv_nonneg.2 hβ.le)
    rw [abs_of_nonneg (by linarith [ht.2])]
    exact div_le_div_of_nonneg_right (by linarith [ht.2]) hA0.le
  have h3 : (t₀ / A) ^ β⁻¹ = 2 ^ β⁻¹ * (t₀ / (2 * A)) ^ β⁻¹ := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; field_simp
  have h4 : (2 : ℝ) ≤ 2 ^ β⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hb
    rwa [Real.rpow_one] at this
  have h5 : 0 ≤ (t₀ / (2 * A)) ^ β⁻¹ := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **`LeadChainsInput` holds** (packets (e)+(f) instantiated with the stubs of packet (d)). Constants:
`h = leadSpacing ν r = νM₁`, `H = 5h = ν(5M₁)`, `δ₀ = 11h/5`, `ρ = 11r + 2h`, `ρT = ρ + H + δ₀`, run lengths `J₀ = J₁ = 3`,
lead-0 domain `Ω₀ = frameDom m (L - κ₀) S₀ S₁ (2H + δ₀ + 2h) (3h + 2H + δ₀)`, lead-1 domain
`Ω₁ = frameDom m (L - κ₁) S₀ S₁ (2h) (2h)` with `κ₁ = 2h + r/√2`, `κ₀ = κ₁ + 2H + δ₀`. -/
theorem leadChainsInput : LeadChainsInput := by
  intro A α β hA hα hα1 hβ hβ1 m L hL hL1 hbox u hu ν o hν hp₀ hp₁ γ hγ hγm t₀ ht₀ ht₀' hνN hνr
  -- scales
  have hA0 : 0 < A := by linarith
  have hr : 0 < leadR A α β L t₀ := leadR_pos hA ht₀ hL
  set r := leadR A α β L t₀ with hr_def
  set U := leadU A β L t₀ with hU_def
  have hU : 0 < U := leadU_pos hA0 ht₀ hL
  have hUL : U ≤ L / 8 := leadU_le_L
  have hUt : U ≤ (t₀ / (2 * A)) ^ β⁻¹ := leadU_le_pow
  have hU1 : U ≤ 1 := by linarith
  set Cl := clr A α β U with hCl_def
  have hCl40 : 40 * r ≤ Cl := forty_leadR_le_rJ hA hα hα1 hβ hβ1 ht₀ hL
  have hClU : Cl ≤ U := clr_le hA hα hα1 hβ hβ1 hU hU1
  have hν500 : ν ≤ r / 500 := nu_le_div_of_hνN hr hνN
  have hLr : 320 * r ≤ L := by linarith
  -- spacings
  set M₁ : ℕ := ⌈r / (2 * √2 * ν)⌉₊ with hM₁_def
  have hM₁ : 0 < M₁ := ceil_spacing_pos hν hr
  set h : ℝ := ν * (M₁ : ℝ) with hh_def
  have hbounds := leadSpacing_bounds hν hr hν500
  have hhs : leadSpacing ν r = h := rfl
  rw [hhs] at hbounds
  have hh0 : 0 < h := by rw [← hhs]; exact leadSpacing_pos hν hr
  have hh2 : 5 * h ≤ 2 * r := hbounds.2.2.2.2
  have hhl : r / (2 * √2) ≤ h := hbounds.1
  set H : ℝ := ν * ((5 * M₁ : ℕ) : ℝ) with hH_def
  have hH5 : H = 5 * h := by rw [hH_def, hh_def]; push_cast; ring
  have hH0 : 0 < H := by rw [hH5]; positivity
  -- constants
  set δ₀ : ℝ := 11 / 5 * h with hδ₀_def
  set ρ : ℝ := 11 * r + 2 * h with hρ_def
  set ρT : ℝ := ρ + H + δ₀ with hρT_def
  set κ₁ : ℝ := 2 * h + r / √2 with hκ₁_def
  set κ₀ : ℝ := κ₁ + 2 * H + δ₀ with hκ₀_def
  have hs2 : r / √2 ≤ r := div_le_self hr.le (Real.one_le_sqrt.2 (by norm_num))
  have hs2' : 0 ≤ r / √2 := by positivity
  -- the stubs
  set S₀ := leadStub0 m u o L ν r H γ with hS₀_def
  set S₁ := leadStub1 m u o L ν r h γ with hS₁_def
  have hP₀ : S₀.PortHyp m L := portHyp_leadStub0 hu hL.le hH0 hr.le
  have hP₁ : S₁.PortHyp m L := portHyp_leadStub1 hu hL.le hh0 hr.le
  have hS₀ := hP₀.valid
  have hS₁ := hP₁.valid
  have hk : S₁.k = S₀.k := rfl
  have hopp : ∀ x : Rd 2, S₁.σ * (x S₁.k - m S₁.k) = -(S₀.σ * (x S₀.k - m S₀.k)) := by
    have hσ' : S₁.σ = -S₀.σ := rfl
    intro x; rw [hk, hσ']; ring
  have hS₀r : S₀.r = r := rfl
  have hS₀η : S₀.η = H := rfl
  have hS₁r : S₁.r = r := rfl
  have hS₁η : S₁.η = h := rfl
  have hsmall₀ : 2 * S₀.r + ((3 : ℕ) + 2) * S₀.η ≤ L / 4 := by
    rw [hS₀r, hS₀η]; push_cast; linarith
  have hsmall₁ : 2 * S₁.r + ((3 : ℕ) + 2) * S₁.η ≤ L / 4 := by
    rw [hS₁r, hS₁η]; push_cast; linarith
  have hconn₀ : 2 * S₀.r + 2 * S₀.η ≤ L / 4 := by rw [hS₀r, hS₀η]; linarith
  have hconn₁ : 2 * S₁.r + 2 * S₁.η ≤ L / 4 := by rw [hS₁r, hS₁η]; linarith
  have hγm' : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) m ≤ L / 32 := fun t ht => mem_closedBall.1 (hγm t ht)
  have h22 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h22] at hνr
  have hg₀ : dist S₀.g (γ 0) ≤ r / 2 := by
    have h1 : dist (gridRound ν o (γ 0)) (γ 0) ≤ √((2 : ℕ) : ℝ) * (ν / 2) := by
      rw [dist_eq_norm]; exact norm_gridRound_sub_le hν o (γ 0)
    rw [h22] at h1
    change dist (gridRound ν o (γ 0)) (γ 0) ≤ r / 2
    have e : √2 * (ν / 2) = (√2 * ν) / 2 := by ring
    linarith
  have hg₁ : dist S₁.g (γ 1) ≤ r / 2 := by
    have h1 : dist (gridRound ν o (γ 1)) (γ 1) ≤ √((2 : ℕ) : ℝ) * (ν / 2) := by
      rw [dist_eq_norm]; exact norm_gridRound_sub_le hν o (γ 1)
    rw [h22] at h1
    change dist (gridRound ν o (γ 1)) (γ 1) ≤ r / 2
    have e : √2 * (ν / 2) = (√2 * ν) / 2 := by ring
    linarith
  -- the domains
  set Ω₀ := frameDom m (L - κ₀) S₀ S₁ (2 * H + δ₀ + 2 * h) (3 * h + 2 * H + δ₀) with hΩ₀_def
  set Ω₁ := frameDom m (L - κ₁) S₀ S₁ (2 * h) (2 * h) with hΩ₁_def
  -- lead 0
  have hrunfar0 : ∀ j < 3, ∀ x ∈ segment ℝ (S₀.run j) (S₀.run (j + 1)), ∀ t ∈ Icc (0 : ℝ) 1,
      U ≤ dist x (γ t) := by
    intro j hj x hx t ht
    have h1 := run_edge_inward hP₀ hsmall₀ hj hx
    have h2 := Stub.le_dist_of_inward (m := m) hS₀ (a := L / 4) (b := L / 32) h1 (hγm t ht)
    linarith
  have hΩγ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) (2 * U) ⊆ Ω₀ := by
    intro t ht y hy
    have hym : dist y m ≤ 9 * L / 32 := by
      have := dist_triangle y (γ t) m; rw [mem_closedBall] at hy; linarith [hγm' t ht]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := abs_sub_coord_le_dist y m i; linarith
    · have h1 := lt_depth_of_ge hP₀ (inward_bounds_of_dist hS₀ hym).1; linarith
    · have h1 := lt_depth_of_ge hP₁ (inward_bounds_of_dist hS₁ hym).1; linarith
  have hΩdep : ∀ x ∈ Ω₀, 2 * H < dep S₀.k S₀.σ (S₀.w2 S₀.k) x := by
    intro x hx; rw [dep_w2_eq]; linarith [hx.2.1]
  have heΩ : S₀.run 3 ∈ Ω₀ := by
    have hd3 : S₀.depth (S₀.run 3) = 3 * H := by rw [Stub.depth_run hS₀, hS₀η]; norm_num
    have hin3 := Stub.inward_run_le (m := m) hP₀ hsmall₀ (le_refl 3)
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rcases eq_or_eq_oc S₀.k i with rfl | rfl
      · have := abs_k_le hP₀ (d := 3 * H) hd3.ge hin3 (by linarith)
        linarith
      · rw [Stub.run_oc]; have := abs_oc_w2_le hP₀; linarith
    · linarith
    · have h1 : -(-(L / 4)) ≤ S₁.σ * (S₀.run 3 S₁.k - m S₁.k) := by rw [hopp]; linarith
      have := lt_depth_of_ge hP₁ h1; linarith
  have hHρ : 2 * H < ρT := by linarith
  have hρCl0 : ρT + 2 * H < Cl := by linarith
  have hg0' : dist S₀.g (γ 0) ≤ ρT := by linarith
  obtain ⟨n₀, i₀, z₀, hz0, hzn, hzrook, hi₀, hn₀, hz1, hzdep, hzv, hfar, hnear⟩ :=
    exists_lead0 (k := S₀.k) (σ := S₀.σ) (w := S₀.w2) (g := S₀.g) (J := 3) (run := S₀.run) (Ω := Ω₀)
      hA hα hα1 hβ hβ1 hγ ht₀ ht₀' hU hU1 hUt hH0 hHρ hρCl0 hg0' hS₀.sign
      (Stub.onGrid_w2 hS₀) (by norm_num) Stub.run_zero (fun j _ => Stub.rookAdj_run hS₀ j)
      (fun j _ => by rw [dep_w2_eq]; exact Stub.depth_run hS₀ j) hrunfar0
      (isOpen_frameDom _ _ _ _ _ _) (convex_frameDom _ _ _ _ _ _) hΩγ hΩdep heΩ
  -- lead 1
  have hδh : 2 * h < δ₀ := by linarith
  have hδH : 2 * δ₀ < H := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hρle : ρ + H + δ₀ ≤ ρT := le_of_eq hρT_def.symm
  have hρCl1 : ρT + 2 * H + δ₀ < Cl := by linarith
  have hg₁γ : dist S₁.g (γ 1) + 2 * H + δ₀ < Cl := by linarith
  have hg₁far : ∀ t ∈ Icc (0 : ℝ) (1 - t₀), U ≤ dist S₁.g (γ t) := by
    intro t ht
    have h1 := two_mul_le_dist_one hA hβ hβ1 hγ ht₀ hUt ht
    have h2 := dist_triangle (γ 1) S₁.g (γ t)
    rw [dist_comm] at hg₁
    linarith
  have hin₁3 := Stub.inward_run_le (m := m) hP₁ hsmall₁ (le_refl 3)
  have hd₁3 : S₁.depth (S₁.run 3) = 3 * h := by rw [Stub.depth_run hS₁, hS₁η]; norm_num
  have he₁far : ∀ t ∈ Icc (0 : ℝ) (1 - t₀), U ≤ dist (S₁.run 3) (γ t) := by
    intro t ht
    have := Stub.le_dist_of_inward hS₁ (a := L / 4) (b := L / 32) hin₁3
      (hγm t ⟨ht.1, by linarith [ht.2]⟩)
    linarith
  have he₁Ω₀ : ∀ q ∈ Ω₀, 2 * H + δ₀ < dist (S₁.run 3) q := by
    intro q hq
    have h1 := depth_sub_le hS₁ q (S₁.run 3)
    rw [abs_le, dist_comm] at h1
    linarith [hq.2.2]
  have he₁run₀ : ∀ i' < 3, ∀ y ∈ segment ℝ (S₀.run i') (S₀.run (i' + 1)), δ₀ < dist (S₁.run 3) y := by
    intro i' hi' y hy
    have h1 := run_edge_inward hP₀ hsmall₀ hi' hy
    have h2 := hin₁3
    rw [hopp] at h2
    have := le_dist_of_sides (k := S₀.k) hS₀.sign (m := m) (x := S₁.run 3) (y := y) (a := L / 4)
      (b := -(L / 4)) (by linarith) h1
    linarith
  have hκ₁L : 0 ≤ L - κ₁ := by linarith
  have hΩ₁dep₁ : ∀ x ∈ Ω₁, 2 * h < dep S₁.k S₁.σ (S₁.w2 S₁.k) x := by
    intro x hx; rw [dep_w2_eq]; exact hx.2.2
  have hΩ₁dep₀ : ∀ x ∈ Ω₁, 2 * h < dep S₀.k S₀.σ (S₀.w2 S₀.k) x := by
    intro x hx; rw [dep_w2_eq]; exact hx.2.1
  have hΩ₁γ : ∀ x, (∃ t ∈ Icc (0 : ℝ) 1, dist x (γ t) ≤ Cl) → x ∈ Ω₁ := by
    rintro x ⟨t, ht, hxt⟩
    have hxm : dist x m ≤ 5 * L / 32 := by
      have := dist_triangle x (γ t) m; linarith [hγm' t ht]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := abs_sub_coord_le_dist x m i; linarith
    · have h1 := lt_depth_of_ge hP₀ (inward_bounds_of_dist hS₀ hxm).1; linarith
    · have h1 := lt_depth_of_ge hP₁ (inward_bounds_of_dist hS₁ hxm).1; linarith
  have hΩ₁Ω₀ : ∀ x, (∃ q ∈ Ω₀, dist x q ≤ 2 * H + δ₀) → x ∈ Ω₁ := by
    rintro x ⟨q, hq, hxq⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := abs_coord_sub_le_add_dist x q m i; have := hq.1 i; linarith
    · have h1 := depth_sub_le hS₀ x q; rw [abs_le] at h1; linarith [hq.2.1]
    · have h1 := depth_sub_le hS₁ x q; rw [abs_le] at h1; linarith [hq.2.2]
  -- points near lead 0's run (inward coordinate `≤ -L/4 + δ₀`) are deep for lead 1
  have hdeep₁ : ∀ x : Rd 2, S₀.σ * (x S₀.k - m S₀.k) ≤ -(L / 4) + δ₀ → 2 * h < S₁.depth x := by
    intro x hx
    have h1 : -(-(L / 4) + δ₀) ≤ S₁.σ * (x S₁.k - m S₁.k) := by rw [hopp]; linarith
    have := lt_depth_of_ge hP₁ h1
    linarith
  have hΩ₁run₀ : ∀ i' < 3, ∀ y ∈ segment ℝ (S₀.run i') (S₀.run (i' + 1)),
      H ≤ dep S₀.k S₀.σ (S₀.w2 S₀.k) y → closedBall y δ₀ ⊆ Ω₁ := by
    intro i' hi' y hy hdy x hx
    rw [dep_w2_eq] at hdy
    rw [mem_closedBall] at hx
    have hyin := run_edge_inward hP₀ hsmall₀ hi' hy
    have hxin : S₀.σ * (x S₀.k - m S₀.k) ≤ -(L / 4) + δ₀ := by
      have := inward_sub_le (k := S₀.k) hS₀.sign m x y; rw [abs_le] at this; linarith
    refine ⟨fun i => ?_, ?_, hdeep₁ x hxin⟩
    · have hxy := abs_coord_sub_le_add_dist x y m i
      rcases eq_or_eq_oc S₀.k i with rfl | rfl
      · have := abs_k_le hP₀ (d := H) hdy hyin (by linarith)
        linarith
      · rw [run_edge_oc hy] at hxy; have := abs_oc_w2_le hP₀; linarith
    · have h1 := depth_sub_le hS₀ x y; rw [abs_le] at h1; linarith
  have hδ₀0 : 0 ≤ δ₀ := by linarith
  have hΩ₁first : ∀ x ∈ cthickening δ₀ (segment ℝ S₀.w2 (S₀.run 1)),
      2 * h < dep S₀.k S₀.σ (S₀.w2 S₀.k) x → x ∈ Ω₁ := by
    intro x hx hdx
    rw [dep_w2_eq] at hdx
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_of_mem_cthickening' (isCompact_segment' _ _) hδ₀0 hx
    have hy' : y ∈ segment ℝ (S₀.run 0) (S₀.run (0 + 1)) := by rw [Stub.run_zero]; exact hy
    have hyin := run_edge_inward hP₀ hsmall₀ (by norm_num) hy'
    have hxin : S₀.σ * (x S₀.k - m S₀.k) ≤ -(L / 4) + δ₀ := by
      have := inward_sub_le (k := S₀.k) hS₀.sign m x y; rw [abs_le] at this; linarith
    refine ⟨fun i => ?_, hdx, hdeep₁ x hxin⟩
    · have hxy' := abs_coord_sub_le_add_dist x y m i
      rcases eq_or_eq_oc S₀.k i with rfl | rfl
      · have := abs_k_le hP₀ (d := 2 * h) hdx.le hxin (by linarith)
        linarith
      · rw [run_edge_oc hy'] at hxy'; have := abs_oc_w2_le hP₀; linarith
  have he₁Ω₁ : S₁.run 3 ∈ Ω₁ := by
    refine ⟨fun i => ?_, ?_, by linarith⟩
    · rcases eq_or_eq_oc S₀.k i with rfl | rfl
      · have := abs_k_le hP₁ (d := 3 * h) hd₁3.ge hin₁3 (by linarith)
        rw [hk] at this
        linarith
      · rw [← hk, Stub.run_oc]; have := abs_oc_w2_le hP₁; linarith
    · have h1 : -(-(L / 4)) ≤ S₀.σ * (S₁.run 3 S₀.k - m S₀.k) := by
        have := hin₁3; rw [hopp] at this; linarith
      have := lt_depth_of_ge hP₀ h1; linarith
  obtain ⟨n₁, z₁, h1z0, h1zn, h1rook, h1n, h1z1, h1dep, h1v, h1e⟩ :=
    exists_lead1 (J₀ := 3) (run₀ := S₀.run) (Ω₀ := Ω₀) (h := h) (δ₀ := δ₀) (ρ := ρ) (D := 2 * h)
      (k₁ := S₁.k) (σ₁ := S₁.σ) (w₁ := S₁.w2) (g₁ := S₁.g) (J₁ := 3) (run₁ := S₁.run)
      (Ω₁ := Ω₁) (c := m) (R := 2 * (L - κ₁) + 1)
      hA hα hα1 hβ hβ1 hγ ht₀ ht₀' hU hU1 hH0 hzrook hi₀ hS₀.sign hz0 hz1 hzdep hfar hnear
      hh0 hδh hδH hρ0 hρle hρCl1 hS₁.sign (Stub.onGrid_w2 hS₁) (by norm_num) Stub.run_zero
      (fun j _ => Stub.rookAdj_run hS₁ j) (fun j _ => by rw [dep_w2_eq]; exact Stub.depth_run hS₁ j)
      hg₁γ hg₁far he₁far he₁Ω₀ he₁run₀ (isOpen_frameDom _ _ _ _ _ _) (convex_frameDom _ _ _ _ _ _)
      (frameDom_subset_ball hκ₁L) hΩ₁dep₁ hΩ₁dep₀ hΩ₁γ hΩ₁Ω₀ hΩ₁run₀ hΩ₁first he₁Ω₁
  -- lead 0's edges avoid lead 1's port side at lead-1 depth `≤ 3h`
  have hz₀avoid : ∀ j < n₀, ∀ x ∈ segment ℝ (z₀ j) (z₀ (j + 1)),
      S₁.σ * (x S₁.k - m S₁.k) ≤ -(L / 4) → S₁.depth x ≤ 3 * h → False := by
    intro j hj x hx hside hdep
    rw [hopp] at hside
    by_cases hji : j < i₀
    · rcases (hfar j hji x hx).1 with ⟨i', hi', hxr⟩ | ⟨q, hq, hdq⟩
      · have := run_edge_inward hP₀ hsmall₀ hi' hxr; linarith
      · have h1 := depth_sub_le hS₁ x q; rw [abs_le] at h1; linarith [hq.2.2]
    · obtain ⟨s, hs, hds⟩ := hnear j (not_lt.1 hji) hj x hx
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      have hxm : dist x m ≤ ρT + 2 * H + L / 32 := by
        have := dist_triangle x (γ s) m; linarith [hγm' s hsI]
      have := (inward_bounds_of_dist hS₀ hxm).2
      linarith
  -- the two stub chains
  have hc₀ : IsStubChain S₀ m L (Icc t₀ 1) γ n₀ z₀ := by
    refine ⟨hzrook, hz0, hzn, fun j hj1 hjn => ?_, fun j hj i => ?_, fun j hj x hx t ht => ?_⟩
    · rw [← dep_w2_eq]; exact hzdep j hj1 hjn
    · rw [hS₀r]
      rcases hzv j hj with ⟨i', hi', he⟩ | ⟨q, hq, hdq⟩
      · rw [he]; have := Stub.margin_run hP₀ hsmall₀ hi' i; rw [hS₀r] at this; linarith
      · have := abs_coord_sub_le_add_dist (z₀ j) q m i; have := hq.1 i; linarith
    · rw [hS₀r]
      by_cases hji : j < i₀
      · have := (hfar j hji x hx).2.2 t ⟨by linarith [ht.1], ht.2⟩; linarith
      · obtain ⟨s, hs, hds⟩ := hnear j (not_lt.1 hji) hj x hx
        have := lead0_clear hA hβ hγ ht₀ hUt hs hds ht
        linarith
  have hc₁ : IsStubChain S₁ m L (Icc 0 (1 - t₀)) γ n₁ z₁ := by
    refine ⟨h1rook, h1z0, h1zn, fun j hj1 hjn => ?_, fun j hj i => ?_, fun j hj x hx t ht => ?_⟩
    · rw [← dep_w2_eq]; exact h1dep j hj1 hjn
    · rw [hS₁r]
      rcases h1v j hj with ⟨i', hi', he⟩ | ⟨q, hq, hdq⟩
      · rw [he]; have := Stub.margin_run hP₁ hsmall₁ hi' i; rw [hS₁r] at this; linarith
      · have := abs_coord_sub_le_add_dist (z₁ j) q m i; have := hq.1 i; linarith
    · rw [hS₁r]
      rcases h1e j hj x hx with ⟨i', hi', hxr⟩ | ⟨_, hclr, _, _⟩
      · have := Stub.le_dist_of_inward hS₁ (a := L / 4) (b := L / 32)
          (run_edge_inward hP₁ hsmall₁ hi' hxr) (hγm t ⟨ht.1, by linarith [ht.2]⟩)
        linarith
      · have := hclr t ht; linarith
  refine ⟨5 * M₁, M₁, n₀, n₁, z₀, z₁, by omega, hM₁, ?_, ?_, ?_, ?_, hc₀, hc₁, ?_, ?_, ?_⟩
  · change r / (2 * √2) ≤ H; linarith
  · change H ≤ 2 * r; linarith
  · exact hhl
  · change h ≤ 2 * r; linarith
  · intro j hj j' hj'
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases h1e j' hj' x hx1 with ⟨i', hi', hxr⟩ | ⟨_, _, hsep, _⟩
    · have hside := run_edge_inward hP₁ hsmall₁ hi' hxr
      have hdep : S₁.depth x ≤ 3 * h := by
        have := run_edge_depth_le hS₁ hxr
        have hi'3 : ((i' : ℝ) + 1) ≤ 3 := by
          have : i' + 1 ≤ 3 := hi'
          exact_mod_cast this
        rw [hS₁η] at this; nlinarith
      exact hz₀avoid j hj x hx0 hside hdep
    · have := hsep j hj x hx0; rw [dist_self] at this; linarith
  · intro j hj
    rw [Set.disjoint_left]
    intro x hx0 hxc
    exact hz₀avoid j hj x hx0 (Stub.inward_connector hP₁ hconn₁ hxc)
      ((Stub.depth_le_zero_of_mem_connector hS₁ hxc).trans (by positivity))
  · intro j' hj'
    rw [Set.disjoint_left]
    intro x hx1 hxc
    have hc0 := Stub.inward_connector hP₀ hconn₀ hxc
    have hcd := Stub.depth_le_zero_of_mem_connector hS₀ hxc
    rcases h1e j' hj' x hx1 with ⟨i', hi', hxr⟩ | ⟨_, _, _, hd0⟩
    · have := run_edge_inward hP₁ hsmall₁ hi' hxr; rw [hopp] at this; linarith
    · rw [dep_w2_eq] at hd0; linarith

end LeadEF

/-- **The two-leads input in dimension 2** (`LeadsInput 2`; ruling D35), from `LeadEF.leadChainsInput` and LEAD-DG's
assembly `exists_leads_two_of_chains`. -/
theorem exists_leads_two : SmallParameterAllDim.R2.Gen.LeadsInput 2 :=
  exists_leads_two_of_chains LeadEF.leadChainsInput

end SmallParameterAllDim.R2.Routing
