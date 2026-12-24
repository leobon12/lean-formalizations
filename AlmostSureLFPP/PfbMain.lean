import AlmostSureLFPP.PfbBase
import AlmostSureLFPP.PfbRigid

/-!
# Step C3, `d = 2`: `main_of : StB2 2 → StB3s 2 → StB3b 2 → StC2 → StC3b`

1. `step_low`, `low_all`: the package at the depths `v ≤ k` by induction on `v`. The step B3s needs a radius `O(v)`, so it is applied to `κ_⌈v⌉`, in the unit of `κ_k`; both are close to the heat kernel at the depths `≤ v`. The change costs a factor `2`, which B3s allows and gives back.
2. `all_depths`: if the package failed for infinitely many `k`, take a depth `v_k` within `1` of the first failure. By 1. `v_k > k`, so the radius of `κ_k` is `O(v_k)`. `rigid_good` and B3s give the package at `v_k`.
3. Convergence is RIGID for the constant sequence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

variable {ψ q s : ℝ} {D : Distribution 2 → LSCMetric (Space 2)}

/-- the conclusion of B3s for the kernels in the canonical world, for given constants -/
def Stp (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (p C₁ B : ℝ) (J : ℕ) (δ₁ Λ₀ v₀ : ℝ) : Prop :=
  ∀ (κ : Mollifier 2) (ρ : ℝ), tsupport κ.1 ⊆ Metric.closedBall 0 ρ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ Λ v : ℝ, Λ₀ ≤ Λ → v₀ * vk ρ ≤ v → RatB ψ q a B J v →
    normLGFLaw 2 {ω | ¬ NearPkg (W₀.M D ω) (W₀.T (some κ) ψ a v ω) C₁ δ₁} ≤ ENNReal.ofReal (p / 8) → (∀ j : ℕ, 1 ≤ j → j ≤ J → W₀.Pkg (some κ) ψ a D (2 * Λ) (2 * p) (v - j)) → W₀.Pkg (some κ) ψ a D (Λ / 2) (p / 2) v

theorem Good.mono {κ : Mollifier 2} {a : Scale → ℝ} {B B' C C' δ p v : ℝ} {J : ℕ} (h : Good ψ q D κ a B J C δ p v) (hB : B ≤ B') (h0 : 0 < C) (hC : C ≤ C') : Good ψ q D κ a B' J C' δ p v :=
  ⟨fun j h1 h2 => (h.1 j h1 h2).trans hB, Mdn.out_le h.2 fun _ h1 => near_mono h1 h0 hC⟩

/-- `v₀ vk(C₀(k+1)) ≤ k/2` for `k` large -/
theorem vk_large {C₀ : ℝ} (hC : 0 < C₀) (v₀ : ℝ) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → v₀ * vk (C₀ * (k + 1)) ≤ k / 2 := by
  have h1 := ((vk_nat hC).const_mul v₀)
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop 0))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h2, h3⟩ := hN k hk
  have h4 : (0 : ℝ) < k := by exact_mod_cast h3
  rw [← mul_div_assoc, div_le_iff₀ h4] at h2
  linarith

/-- **the package at the depths `v ≤ k`**; `C₁` is the constant of `Good`, B3s is used with `2C₁` -/
theorem low_all (hψ : 0 < ψ) (hs : 0 < s) {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) {p B C₁ δ₁ Λ₀ v₀ : ℝ} {J : ℕ} (hp : 0 < p) (hC₁ : 1 ≤ C₁) (hst : Stp ψ q D p (2 * C₁) B J δ₁ Λ₀ v₀)
    (hg : ∃ v₁ : ℝ, ∀ v ≥ v₁, ∀ k : ℕ, v ≤ k → Good ψ q D (κ k) (md ψ s (κ k)) B J C₁ δ₁ (p / 16) v)
    (hb : ∀ V : ℝ, ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ k : ℕ, ∀ v ∈ Icc 0 V, W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ Λ₀ ≤ Λ ∧ ∀ (k : ℕ) (v : ℝ), 0 ≤ v → v ≤ k → W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v := by
  obtain ⟨C₀, hC₀, hsupp⟩ := hκ.supp
  obtain ⟨c, C, hc, hC, hcl⟩ := close2 hκ
  obtain ⟨v₁, hg⟩ := hg
  -- the change of the kernel costs the factor `2`
  set η : ℝ := Real.log 2 / (2 * ψ) with hη
  have hη0 : 0 < η := div_pos (Real.log_pos one_lt_two) (by positivity)
  have hE : Real.exp (ψ * η) ^ 2 = 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (ψ * η) = Real.log 2 by rw [hη]; push_cast; field_simp, Real.exp_log two_pos]
  obtain ⟨V, hV0, hV⟩ := small_large (c := c) (C := C) (η := η / 2) (q := p / 16 / 2) hc hC (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := vk_large hC₀ v₀
  set V₂ : ℝ := max v₁ (max (V + J) (max N 1)) with hV₂
  obtain ⟨Λ₁, hΛ₁, hb⟩ := hb V₂
  refine ⟨max Λ₀ Λ₁, le_max_of_le_right hΛ₁, le_max_left _ _, ?_⟩
  have hΛ : 1 ≤ max Λ₀ Λ₁ := le_max_of_le_right hΛ₁
  have key : ∀ (n k : ℕ) (v : ℝ), 0 ≤ v → v ≤ k → v ≤ V₂ + n → W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D (max Λ₀ Λ₁) p v := fun n => by
    induction n with
    | zero => exact fun k v h0 _ h2 => (hb k v ⟨h0, by simpa using h2⟩).mono (by linarith) (le_max_right _ _) le_rfl
    | succ n ih =>
      intro k v h0 h1 h2
      push_cast at h2
      by_cases h3 : v ≤ V₂
      · exact (hb k v ⟨h0, h3⟩).mono (by linarith) (le_max_right _ _) le_rfl
      push Not at h3
      have k1 : v₁ ≤ v := (le_max_left _ _).trans h3.le
      have k2 : V + J ≤ v := ((le_max_left _ _).trans (le_max_right _ _)).trans h3.le
      have k3 : (N : ℝ) ≤ v := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h3.le
      have k4 : (1 : ℝ) ≤ v := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h3.le
      have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
      set m : ℕ := ⌈v⌉₊ with hm
      have m1 : v ≤ m := Nat.le_ceil v
      have m2 : (m : ℝ) < v + 1 := Nat.ceil_lt_add_one h0
      have hclo : ∀ w : ℝ, V ≤ w → w ≤ v → ∀ i i' : ℕ, v ≤ i → v ≤ i' → normLGFLaw 2 {ω | ¬ Clo (κ i) (κ i') η w ω} ≤ ENNReal.ofReal (p / 16) := fun w hw hw' i i' hi hi' =>
        hcl i i' η w (p / 16) hη0 (hV0.trans hw) (by positivity) (hV w hw i (hw'.trans hi)) (hV w hw i' (hw'.trans hi'))
      have hgd := hg v k1 k h1
      have g1 := near_close (κ' := κ m) hψ hη0.le (by linarith) (by positivity) (by positivity) hgd.2 (hclo v (by linarith) le_rfl k m h1 m1)
      rw [hE] at g1
      have hr : v₀ * vk (C₀ * (m + 1)) ≤ v := (hN m (by exact_mod_cast k3.trans m1)).trans (by linarith)
      have g2 := hst (κ m) _ (hsupp m) (md ψ s (κ k)) (md_pos hs _) (max Λ₀ Λ₁) v (le_max_left _ _) hr hgd.1 (g1.trans (ENNReal.ofReal_le_ofReal (by linarith))) fun j hj1 hj2 => by
        have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have hj2' : (j : ℝ) ≤ J := by exact_mod_cast hj2
        have g3 := pkg_close (κ' := κ m) hψ hη0.le (by linarith) hp.le (by positivity) (ih k (v - j) (by linarith) (by linarith) (by linarith)) (hclo (v - j) (by linarith) (by linarith) k m h1 m1)
        rw [hE] at g3
        exact g3.mono (by linarith) le_rfl (by linarith)
      have g4 := pkg_close (κ' := κ k) hψ hη0.le (by linarith) (by positivity) (by positivity) g2 (hclo v (by linarith) le_rfl m k m1 h1)
      rw [hE] at g4
      exact g4.mono (by linarith) (by linarith) (by linarith)
  intro k v h0 h1
  obtain ⟨n, hn⟩ := exists_nat_ge (v - V₂)
  exact key n k v h0 h1 (by linarith)

/-- **the package at all depths, for `k ≥ k₀`** -/
theorem all_depths {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) (hs : 0 < s) {p B C₁ δ₁ Λ₀ v₀ Λ : ℝ} {J : ℕ} (hp : 0 < p) (hΛ : 1 ≤ Λ) (hΛ₀ : Λ₀ ≤ Λ) (hst : Stp ψ q D p C₁ B J δ₁ Λ₀ v₀)
    (hlow : ∀ (k : ℕ) (v : ℝ), 0 ≤ v → v ≤ k → W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v)
    (hg : ∀ (k : ℕ → ℕ) (v : ℕ → ℝ), Tendsto k atTop atTop → (∀ n, (k n : ℝ) ≤ v n) → (∀ n w, 0 ≤ w → w ≤ v n - 1 → W₀.Pkg (some (κ (k n))) ψ (md ψ s (κ (k n))) D Λ p w) → ∀ᶠ n in atTop, Good ψ q D (κ (k n)) (md ψ s (κ (k n))) B J C₁ δ₁ (p / 8) (v n)) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ v : ℝ, 0 ≤ v → W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v := by
  by_contra hcon
  push Not at hcon
  -- depths near the first failure
  have hfirst : ∀ n : ℕ, ∃ (k : ℕ) (v : ℝ), n ≤ k ∧ 0 ≤ v ∧ ¬ W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v ∧ ∀ w, 0 ≤ w → w ≤ v - 1 → W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p w := fun n => by
    classical
    obtain ⟨k, hk, v, hv, hbad⟩ := hcon n
    have hex : ∃ i : ℕ, ∃ v : ℝ, 0 ≤ v ∧ v < i ∧ ¬ W₀.Pkg (some (κ k)) ψ (md ψ s (κ k)) D Λ p v := ⟨⌊v⌋₊ + 1, v, hv, by push_cast; exact Nat.lt_floor_add_one v, hbad⟩
    obtain ⟨v', h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨k, v', hk, h1, h3, fun w hw hw' => ?_⟩
    by_contra h4
    have h5 : 1 ≤ Nat.find hex := by
      have : (0 : ℝ) < Nat.find hex := by linarith
      exact_mod_cast this
    exact Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨w, hw, by rw [Nat.cast_sub h5, Nat.cast_one]; linarith, h4⟩
  choose k v hnk hv0 hbad hgood using hfirst
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hnk tendsto_id
  have hkv : ∀ n, (k n : ℝ) ≤ v n := fun n => by
    by_contra h
    exact hbad n (hlow _ _ (hv0 n) (not_le.1 h).le)
  obtain ⟨C₀, hC₀, hsupp⟩ := hκ.supp
  obtain ⟨N, hN⟩ := vk_large hC₀ v₀
  obtain ⟨n, h1, h2, h3⟩ := ((hg k v hk hkv hgood).and ((hk.eventually_ge_atTop N).and (hk.eventually_ge_atTop J))).exists
  have h4 : (J : ℝ) ≤ k n := by exact_mod_cast h3
  have h5 := hst (κ (k n)) _ (hsupp (k n)) (md ψ s (κ (k n))) (md_pos hs _) Λ (v n) hΛ₀ ((hN _ h2).trans (by linarith [hkv n, hv0 n, (Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n)])) h1.1 h1.2 fun j hj1 hj2 => by
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ J := by exact_mod_cast hj2
    exact (hgood n (v n - j) (by linarith [hkv n]) (by linarith)).mono (by linarith) (by linarith) (by linarith)
  exact hbad n (h5.mono (by linarith) (by linarith) (by linarith))

/-- **Step C3, `d = 2`**, from its four hypotheses -/
theorem main_of (hB2 : Skel.StB2 2) (hB3s : Skel.StB3s 2) (hB3b : Skel.StB3b 2) (hC2 : Skel.StC2) : Skel.StC3b := by
  intro κ hκ ψ q D s hψ hq hD hs hs1 hN p hp
  have hs2 : 2 * s ≤ 3 := by
    have h1 : 1 ≤ 100 * √((2 : ℕ) : ℝ) := by
      have : 1 ≤ √((2 : ℕ) : ℝ) := Real.one_le_sqrt.2 (by norm_num)
      linarith
    have h2 : 1 / (100 * √((2 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by linarith)).2 h1
    linarith
  obtain ⟨pR, hpR, hR⟩ := rigP hC2
  obtain ⟨p₀, hp₀, -, h3⟩ := hB3s le_rfl none
  set p₁ : ℝ := min p (min pR p₀) with hp₁
  have hp1 : 0 < p₁ := lt_min hp (lt_min hpR hp₀)
  have hp2 : p₁ ≤ p := min_le_left _ _
  have hp3 : p₁ ≤ pR := (min_le_right _ _).trans (min_le_left _ _)
  have hp4 : p₁ ≤ p₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨B, C, hB, hC, H1⟩ := heat_good hB2 hκ hq hD hs (p := p₁ / 16) (by positivity)
  obtain ⟨B', C', -, hC', H2⟩ := rigid_good hB2 hR hκ hq hD hs hs1 hN (p := p₁ / 8) (by positivity)
  set C₁ : ℝ := max C C' with hC₁
  have hC1 : 1 ≤ C₁ := le_max_of_le_left hC
  obtain ⟨J, δ₁, Λ₀, v₀, -, hδ, -, -, hst⟩ := h3 ψ q D hD p₁ (2 * C₁) (max B B') hp1 hp4 (by linarith) (le_max_of_le_left hB)
  have hst' : Stp ψ q D p₁ (2 * C₁) (max B B') J δ₁ Λ₀ v₀ := fun κ' ρ hρ => hst (normLGFLaw 2) W₀ rfl (some κ') ρ hρ
  obtain ⟨Λ, hΛ, hΛ₀, hlow⟩ := low_all hψ hs hκ hp1 hC1 hst' (by
    obtain ⟨v₁, h⟩ := H1 J δ₁ hδ
    exact ⟨v₁, fun v hv k hk => (h v hv k hk).mono (le_max_left _ _) (by linarith) (le_max_left _ _)⟩) fun V => base hB3b hκ hD hs hs2 V hp1
  obtain ⟨k₀, hk₀⟩ := all_depths hκ hs hp1 hΛ hΛ₀ hst' hlow fun k v hk hkv hpk =>
    (H2 J δ₁ Λ hδ hΛ k v hk hkv fun n w h0 h1 => (hpk n w h0 h1).mono (by linarith) le_rfl hp3).mono fun n h => h.mono (le_max_right _ _) (by linarith) ((le_max_right C C').trans (by linarith))
  refine ⟨Λ, k₀, hΛ, fun k hk {Ω} _ P _ W hW => ?_⟩
  rw [med_eq W hW]
  refine ⟨fun v hv => (pkg_all (hk₀ k hk v hv) W hW).mono (by linarith) le_rfl hp2, convP_of_seq hψ (md_pos hs _) fun v hv => ?_⟩
  obtain ⟨C₀, -, hsupp⟩ := hκ.supp
  exact conv_of_pkg hR hq hD hs hs1 hN hΛ (κ := fun _ => κ k) (ρ := fun _ => C₀ * (k + 1)) (fun _ => hsupp k) hv (tendsto_const_nhds.div_atTop hv) (fun n w h0 _ => (hk₀ k hk w h0).mono (by linarith) le_rfl hp3) P W hW

end AlmostSureLFPP.Pfb
