import NonposCharge.Proofs.S08ConChain
import NonposCharge.Proofs.S08ConCub

/-!
# Proposition 5.7 (`prop:cone`): chains inside cubes and along connected sets
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

open Sha NonposCharge.Proofs.Con

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

namespace Con.Good

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {X : MeshPoints S ξ} {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {l : ℕ}
  {v : ℕ → Space d → Zd d} (h : Good X D t ω l v)

include h in
theorem le_sup {z : Space d} (hz : z ∈ D.geo.dom) : S.H 0 l z ω ≤ supOn (fun x => S.H 0 l x ω) D.geo.dom := by
  have := h.hξ
  have hc : Continuous fun x => S.H 0 l x ω := S.continuous_H l.cast_nonneg ω
  have h1 : BddAbove ((fun x => S.H 0 l x ω) '' closure D.geo.dom) := D.geo.isBounded_dom.isCompact_closure.bddAbove_image hc.continuousOn
  exact le_csSup (h1.mono (image_mono subset_closure)) ⟨z, hz, rfl⟩

include h in
theorem cCost_pos : 0 < S.cCost ξ D t l ω := by
  have := h.B_pos l; unfold Setup.cCost; positivity

include h in
/-- The cost of `M` routes of level `ℓ`. -/
theorem cost_le_cCost {R M : ℝ} (hM : M ≤ 2 * (3 * R * (2 : ℝ) ^ (l : ℝ)) ^ d)
    (hbud : 2 * (3 * R) ^ d * (2 * D.C₀) * D.P₀.eval (l : ℝ) ≤ (2 : ℝ) ^ (l : ℝ)) :
    M * (Real.exp (ξ * supOn (fun x => S.H 0 l x ω) D.geo.dom) * (D.P₀.eval (l : ℝ) * unit D t l)) ≤ S.cCost ξ D t l ω := by
  have hC := h.C₀_pos
  have hBl := h.B_pos l
  have hP := h.eval_ge l
  have hl : (0 : ℝ) < (2 : ℝ) ^ (l : ℝ) := Real.rpow_pos_of_pos two_pos _
  have e0 : (2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
  have e1 : (2 : ℝ) ^ (((d : ℝ) + 1) * l) = ((2 : ℝ) ^ (l : ℝ)) ^ d * (2 : ℝ) ^ (l : ℝ) := by
    rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (l : ℝ) := Real.one_le_rpow one_le_two l.cast_nonneg
  set E := Real.exp (ξ * supOn (fun x => S.H 0 l x ω) D.geo.dom) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hn := Sha.two_rpow_pos (l : ℝ)
  have h2 : M * (2 * D.C₀ * D.P₀.eval (l : ℝ)) ≤ ((2 : ℝ) ^ (l : ℝ)) ^ d * (2 : ℝ) ^ (l : ℝ) := by
    calc M * (2 * D.C₀ * D.P₀.eval (l : ℝ)) ≤ 2 * (3 * R * (2 : ℝ) ^ (l : ℝ)) ^ d * (2 * D.C₀ * D.P₀.eval (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = ((2 : ℝ) ^ (l : ℝ)) ^ d * (2 * (3 * R) ^ d * (2 * D.C₀) * D.P₀.eval (l : ℝ)) := by rw [mul_pow (3 * R)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbud (by positivity)
  calc _ = M * (2 * D.C₀ * D.P₀.eval (l : ℝ)) * ((2 : ℝ) ^ (-(l : ℝ)) * D.B (t - l) * E) := by unfold unit; ring
    _ ≤ ((2 : ℝ) ^ (l : ℝ)) ^ d * (2 : ℝ) ^ (l : ℝ) * ((2 : ℝ) ^ (-(l : ℝ)) * D.B (t - l) * E) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((2 : ℝ) ^ (l : ℝ)) ^ d * ((2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ))) * (D.B (t - l) * E) := by ring
    _ ≤ ((2 : ℝ) ^ (l : ℝ)) ^ d * (2 : ℝ) ^ (l : ℝ) * (D.B (t - l) * E) := by
        rw [e0]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    _ = _ := by unfold Setup.cCost; rw [e1]; ring

include h in
/-- The middle part in (a): routes of level `ℓ` along a connected union of cubes. -/
theorem along (hlT : l ≤ ⌊t⌋₊) {R : ℝ} (hR : 1 ≤ R) (hcR : D.geo.core ⊆ cbox 0 R)
    (hbud : 2 * (3 * R) ^ d * (2 * D.C₀) * D.P₀.eval (l : ℝ) ≤ (2 : ℝ) ^ (l : ℝ)) {F : Finset (Zd d)}
    (hT : IsPreconnected (⋃ w ∈ F, lcube ((2 : ℝ) ^ (-(l : ℝ))) w)) (hTc : (⋃ w ∈ F, lcube ((2 : ℝ) ^ (-(l : ℝ))) w) ⊆ D.geo.core)
    {x x' : Space d} (hx : x ∈ ⋃ w ∈ F, lcube ((2 : ℝ) ^ (-(l : ℝ))) w) (hx' : x' ∈ ⋃ w ∈ F, lcube ((2 : ℝ) ^ (-(l : ℝ))) w) :
    Joined ξ (S.sharp t ω) (⋃ y ∈ ⋃ w ∈ F, lcube ((2 : ℝ) ^ (-(l : ℝ))) w, cbox y (rad D l)) (X.pt t l (v l x) ω) (X.pt t l (v l x') ω)
      (ENNReal.ofReal (S.cCost ξ D t l ω)) := by
  have hs := Sha.two_rpow_pos (l : ℝ)
  have hs1 : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  obtain ⟨n, z, hn, hz0, hzn, hzT, hzs⟩ := exists_cube_chain hs.le hT hx hx'
  have h1 := h.chain_level le_rfl hlT (fun a => hTc (hzT a)) (fun a => subset_biUnion_of_mem (u := fun y => cbox y (rad D l)) (hzT a))
    (b := supOn (fun x => S.H 0 l x ω) D.geo.dom) (fun a q hq => h.le_sup (h.sub_dom (hTc (hzT a)) le_rfl hq))
    (fun a k => (hzs a k).trans (by linarith)) n
  rw [hz0, hzn] at h1
  refine h1.mono subset_rfl (ENNReal.ofReal_le_ofReal (h.cost_le_cCost (R := R) ?_ hbud))
  have hcard := card_le_of_subset hs hs1 hR (hTc.trans hcR)
  have e : 3 * R / (2 : ℝ) ^ (-(l : ℝ)) = 3 * R * (2 : ℝ) ^ (l : ℝ) := by rw [Real.rpow_neg two_pos.le, div_inv_eq_mul]
  rw [e] at hcard
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (l : ℝ) := Real.one_le_rpow one_le_two l.cast_nonneg
  have h3 : 1 ≤ (3 * R * (2 : ℝ) ^ (l : ℝ)) ^ d := one_le_pow₀ (by nlinarith)
  have h4 : (n : ℝ) ≤ F.card + 1 := by exact_mod_cast hn
  linarith

include h in
/-- The middle part in (b): routes of level `ℓ` from `y_ℓ(x)` to `y_ℓ(x')`. -/
theorem across (hlT : l ≤ ⌊t⌋₊) {R : ℝ} (hR : 1 ≤ R) (hcR : D.geo.core ⊆ cbox 0 R)
    (hbud : 2 * (3 * R) ^ d * (2 * D.C₀) * D.P₀.eval (l : ℝ) ≤ (2 : ℝ) ^ (l : ℝ)) {y : Space d} {r : ℝ} (hB : cbox y r ⊆ D.geo.core)
    (hr : 4 * rad D l ≤ r) {j : ℕ} (hj : l ≤ j) (x x' : Space d) :
    Joined ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (X.pt t l (v l (yp D y r x l)) ω) (X.pt t l (v l (yp D y r x' l)) ω)
      (ENNReal.ofReal (S.cCost ξ D t l ω)) := by
  have hp := h.rad_pos l
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (l : ℝ) := Real.one_le_rpow one_le_two l.cast_nonneg
  have e0 : (2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
  have hrR : r ≤ R := by
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    have hm : ∀ s : ℝ, |s| ≤ r → |y i₀ + s| ≤ R := fun s hs => by
      have := hcR (hB (show (WithLp.toLp 2 fun i => y i + s : Space d) ∈ cbox y r from fun i => by
        change |y i + s - y i| ≤ r; rwa [add_sub_cancel_left])) i₀
      simpa using this
    have h3 := (abs_le.1 (hm r (abs_of_nonneg (by linarith)).le)).2
    have h4 := (abs_le.1 (hm (-r) (by rw [abs_neg, abs_of_nonneg (by linarith)]))).1
    linarith
  have hV : (2 : ℝ) ^ (8 - (j : ℝ)) ≤ 2 * rad D l := by
    have e : (2 : ℝ) ^ (8 - (j : ℝ)) = 2 * (128 * (2 : ℝ) ^ (-(j : ℝ))) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num; ring
    rw [e]
    linarith [h.rad_ge j, h.rad_anti le_rfl hj]
  have hsub : cbox y (r - 3 * rad D l) ⊆ D.geo.core := (cbox_le (by linarith)).trans hB
  set N := ⌈2 * r * (2 : ℝ) ^ (l : ℝ)⌉₊ with hN
  have hN1 : 2 * r * (2 : ℝ) ^ (l : ℝ) ≤ N := Nat.le_ceil _
  have hr00 : 0 < r := by linarith
  have hr0 : 0 < 2 * r * (2 : ℝ) ^ (l : ℝ) := by positivity
  have hN2 : (N : ℝ) ≤ 2 * r * (2 : ℝ) ^ (l : ℝ) + 1 := (Nat.ceil_lt_add_one hr0.le).le
  refine (h.seg_level le_rfl hlT (A := cbox y (r - 3 * rad D l)) (convex_cbox' _ _) hsub
    (fun z hz q hq => cbox_le (by linarith) (cbox_trans hq hz)) (b := supOn (fun x => S.H 0 l x ω) D.geo.dom)
    (fun z hz q hq => h.le_sup (h.sub_dom (hsub hz) le_rfl hq)) (h.yp_mem hr le_rfl x) (h.yp_mem hr le_rfl x') (N := N)
    (Nat.ceil_pos.2 hr0) fun k => ?_).mono subset_rfl (ENNReal.ofReal_le_ofReal (h.cost_le_cCost (R := R) ?_ hbud))
  · have h3 := h.yp_mem (y := y) hr le_rfl x k
    have h4 := h.yp_mem (y := y) hr le_rfl x' k
    rw [abs_sub_comm] at h4
    have h5 := abs_sub_le (yp D y r x l k) (y k) (yp D y r x' l k)
    have h6 : 2 * r ≤ N * (2 : ℝ) ^ (-(l : ℝ)) := by
      calc 2 * r = 2 * r * (2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) := by rw [mul_assoc, e0, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hN1 (Sha.two_rpow_pos _).le
    linarith
  · have h3 : (1 : ℝ) ≤ 3 * R * (2 : ℝ) ^ (l : ℝ) := by nlinarith
    have h4 : 3 * R * (2 : ℝ) ^ (l : ℝ) ≤ (3 * R * (2 : ℝ) ^ (l : ℝ)) ^ d := le_self_pow₀ h3 (NeZero.ne d)
    have h5 : r * (2 : ℝ) ^ (l : ℝ) ≤ R * (2 : ℝ) ^ (l : ℝ) := mul_le_mul_of_nonneg_right hrR (by linarith)
    nlinarith

end Con.Good

/-- **Proposition 5.7** (`prop:cone`). -/
theorem chains_in_cubes (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
      let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
      ∀ l : ℕ, X.depth D t ω ≤ l → l ≤ ⌊t⌋₊ →
        (∀ (F : Finset (Zd d)) (T : Set (Space d)),
          T = (⋃ v ∈ F, {x : Space d | ∀ i, (2 : ℝ) ^ (-(l : ℝ)) * v i ≤ x i ∧ x i ≤ (2 : ℝ) ^ (-(l : ℝ)) * (v i + 1)}) →
          IsConnected T → T ⊆ G.core → ∀ x ∈ T, ∀ x' ∈ T,
            (∃ Q : ℝ → Space d, IsPolygonal Q x x' ∧
              (∀ s ∈ Icc (0 : ℝ) 1, ∃ y ∈ T, Q s ∈ cbox y (P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)))) ∧
              weightedLength ξ (S.sharp t ω) Q ≤
                ENNReal.ofReal (S.gCost ξ D t l x ω + S.gCost ξ D t l x' ω + S.cCost ξ D t l ω)) ∧
            ∃ (Q : ℝ → Space d) (u u' : Space d), IsPolygonal Q u u' ∧
              u ∈ cbox x (P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ))) ∧ u' ∈ cbox x' (P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ))) ∧
              (∀ s ∈ Icc (0 : ℝ) 1, ∃ y ∈ T, Q s ∈ cbox y (P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)))) ∧
              weightedLength ξ (S.sharp t ω) Q ≤ ENNReal.ofReal (S.cCost ξ D t l ω)) ∧
        ∀ j : ℕ, l ≤ j → j ≤ ⌊t⌋₊ → ∀ (y : Space d) (r : ℝ), cbox y r ⊆ G.core →
          4 * P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) ≤ r → ∃ f : Space d → Space d,
            (∀ x ∈ cbox y r, f x ∈ cbox y r ∧
              weightedDistanceIn ξ (S.sharp t ω) (cbox x (8 * P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) x (f x) ≤
                ENNReal.ofReal (S.gCost ξ D t j x ω)) ∧
            ∀ x ∈ cbox y r, ∀ x' ∈ cbox y r,
              weightedDistanceIn ξ (S.sharp t ω) (cbox y (r - (2 : ℝ) ^ (8 - (j : ℝ)))) (f x) (f x') ≤
                ENNReal.ofReal (S.gCost ξ D t l x ω + S.gCost ξ D t l x' ω + S.cCost ξ D t l ω) := by
  obtain ⟨m₁, hm₁⟩ := chain_half hd hξ hq G K₀ hP₀ hC₀
  obtain ⟨m₂, hm₂⟩ := exists_rad_succ_le hP₀.coeff_nonneg
  obtain ⟨m₃, hm₃⟩ := exists_poly_le P₀ one_pos G.rad_pos
  obtain ⟨m₄, hm₄⟩ := exists_poly_le ((Polynomial.C 12 * P₀ + 1) * P₀ * Polynomial.C (2 * C₀)) (by norm_num : (0 : ℝ) < 1 / 50)
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨R, hR, hcR⟩ : ∃ R : ℝ, 1 ≤ R ∧ G.core ⊆ cbox 0 R := by
    obtain ⟨R, hR⟩ := (G.isBounded_dom.subset G.core_subset).subset_closedBall 0
    exact ⟨max 1 R, le_max_left _ _, fun x hx => mem_cbox_of_norm_le ((mem_closedBall_iff_norm.1 (hR hx)).trans (le_max_right _ _))⟩
  obtain ⟨m₅, hm₅⟩ := exists_poly_le (Polynomial.C (2 * (3 * R) ^ d * (2 * C₀)) * P₀) one_pos one_pos
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) m₅), fun m₀ hm₀ Ω _ P S X Θ B hB t ht => ?_⟩
  filter_upwards [hm₁ m₀ (by omega) X Θ B hB t ht, ae_band_split hd S t] with ω hω hsplit
  intro D l hl hlT
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hdep : ∀ j, l ≤ j → X.depth D t ω ≤ j := fun j hj => hl.trans (by exact_mod_cast hj)
  have hgood : ∀ j, l ≤ j → j ≤ ⌊t⌋₊ → D.m₀ ≤ j ∧ X.GoodLevel D t j ω := fun j hkj hj =>
    goodLevel_of_depth_le X D t ω (hdep j hkj) (hcast j hj)
  have hm₀l : m₀ ≤ l := (hgood l le_rfl hlT).1
  have hv : ∀ (i : ℕ) (x : Space d), ∃ w : Zd d, l ≤ i → i ≤ ⌊t⌋₊ → (X.labels D t ω).IsNear i x w := fun i x => by
    by_cases h : l ≤ i ∧ i ≤ ⌊t⌋₊
    · obtain ⟨w, hw⟩ := (hP₀.component (X.labels D t ω) i G.isBounded_dom h.2 (hgood i h.1 h.2).2.1).2 x
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hv using hv
  have h : Good X D t ω l v :=
    { hξ := hξ
      poly := hP₀
      C₀_pos := hC₀
      split := fun i hi z => hsplit i (hcast i hi) z
      B_pos := fun i => by
        refine hB.pos _ ?_
        rcases hB.index with h | h
        · rw [h] at ht ⊢
          obtain ⟨n, rfl⟩ := ht
          exact ⟨n - i, by simp⟩
        · rw [h]; trivial
      near := fun i hi hiT x => hv i x hi hiT
      evR := fun i hi hiT => (hgood i hi hiT).2.1
      evO := fun i hi hiT => (hgood i hi hiT).2.2.2
      rad_le := fun i hi => by
        have h1 := hm₃ i (by omega)
        have h2 : (2 : ℝ) ^ (1 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
        calc P₀.eval (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ)) ≤ G.rad * (2 : ℝ) ^ (1 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Sha.two_rpow_pos _).le
          _ = G.rad := by rw [mul_assoc, h2, mul_one]
      rad_succ := fun i hi => hm₂ i (by omega)
      bud := fun i hi => by simpa using hm₄ i (by omega) }
  have hbud : 2 * (3 * R) ^ d * (2 * D.C₀) * D.P₀.eval (l : ℝ) ≤ (2 : ℝ) ^ (l : ℝ) := by
    have := hm₅ l (by omega)
    rwa [Polynomial.eval_mul, Polynomial.eval_C, one_mul, one_mul] at this
  have hf := (S.sharp t ω).continuous
  have hc0 := h.cCost_pos
  have hch : ∀ i, l ≤ i → i ≤ ⌊t⌋₊ → ∀ x ∈ G.core, Joined ξ (S.sharp t ω) (cbox x (rad D i)) (X.pt t i (v i x) ω) x
      (ENNReal.ofReal (1 / 2 * S.gCost ξ D t i x ω)) := fun i hi hiT x hx =>
    hω x hx i (hdep i hi) (hcast i hiT) _ (h.near i hi hiT x)
  refine ⟨?_, ?_⟩
  · rintro F T rfl hT hTc x hx x' hx'
    have hmid := h.along hlT hR hcR hbud hT.isPreconnected hTc hx hx'
    have hg := h.gCost_pos hlT x
    have hg' := h.gCost_pos hlT x'
    refine ⟨?_, ?_⟩
    · have h1 := Con.Joined.symm hf (hch l le_rfl hlT x (hTc hx))
      have h2 := hch l le_rfl hlT x' (hTc hx')
      obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ((h1.mono (subset_biUnion_of_mem (u := fun y => cbox y (rad D l)) hx) le_rfl).trans hf hmid).trans hf
        (h2.mono (subset_biUnion_of_mem (u := fun y => cbox y (rad D l)) hx') le_rfl)
      refine ⟨Q, hQ1, fun s hs => ?_, hQ3.trans ?_⟩
      · obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hQ2 hs)
        exact ⟨y, hy, hy'⟩
      · rw [← ENNReal.ofReal_add (by positivity) hc0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hmid
      refine ⟨Q, _, _, hQ1, h.pt_mem_rad le_rfl hlT x, h.pt_mem_rad le_rfl hlT x', fun s hs => ?_, hQ3⟩
      obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hQ2 hs)
      exact ⟨y, hy, hy'⟩
  · intro j hj hjT y r hB' hr
    have hr' : 4 * rad D l ≤ r := by unfold rad; rw [← mul_assoc]; exact hr
    have hpj := h.rad_pos j
    refine ⟨fun x => X.pt t j (v j (yp D y r x j)) ω, fun x hx => ⟨?_, ?_⟩, fun x hx x' hx' => ?_⟩
    · exact cbox_le (by linarith) (cbox_trans (h.pt_mem_rad hj hjT _) (h.yp_mem hr' hj x))
    · have hg := h.gCost_pos hjT x
      have ht0 := h.term_pos x j
      have h1 := (Con.Joined.symm hf (hch j hj hjT x (hB' hx))).mono (cbox_le (by linarith : rad D j ≤ 8 * rad D j)) le_rfl
      have h2 := Con.Joined.dist_le (h1.trans hf (h.to_yp hB' hr' hx hj hjT))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
      have e : 8 * P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) = 8 * rad D j := by unfold rad; rw [← mul_assoc]
      rw [e]
      exact h2.trans (ENNReal.ofReal_le_ofReal (by linarith [h.term_le_gCost le_rfl hjT x]))
    · have hg := h.gCost_pos hlT x
      have hg' := h.gCost_pos hlT x'
      have h1 := Con.Joined.symm hf (h.descend hB' hr' hx hj hjT)
      have h2 := h.descend hB' hr' hx' hj hjT
      have h3 := h.across hlT hR hcR hbud hB' hr' hj x x'
      have h4 := Con.Joined.dist_le ((h1.trans hf h3).trans hf h2)
      rw [← ENNReal.ofReal_add hg.le hc0.le, ← ENNReal.ofReal_add (by positivity) hg'.le] at h4
      exact h4.trans (ENNReal.ofReal_le_ofReal (by linarith))

end NonposCharge.Proofs
