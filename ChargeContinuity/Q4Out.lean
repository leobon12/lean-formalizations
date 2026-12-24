import ChargeContinuity.Q4Cone

/-!
# `StQ4`, part 3: the exterior path (deterministic)

`g` on the sphere `|z| = s₀` near `s₀x`, `e` the direction from `g` to `x`. The cone about the ray `g + se` of aperture `1/4`, up to `x`, lies in `{|z| - s₀ ≥ |z-g|/2}`.
`ext_path`: a chain of small balls from `x` to `y_J ≈ g + 2^{-J}e`, then the connections of `StD3`(a) in the cone with vertex `g`. Here `ρ = 2^{-J}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal RealInnerProductSpace

namespace ChargeContinuity.Q4

variable {d : ℕ} {M : ExtMetric (Space d)}

/-- entrance point `g` of the contact `x` -/
structure Ent (x g : Space d) (s₀ ρ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1 / 100
  norm_x : ‖x‖ = 1
  le_s₀ : 1 - 10 * ρ ≤ s₀
  s₀_le : s₀ ≤ 1 - 9 * ρ
  norm_g : ‖g‖ = s₀
  near : ‖g - s₀ • x‖ ≤ ρ / 100

variable {x g : Space d} {s₀ ρ : ℝ}

theorem Ent.radius (H : Ent x g s₀ ρ) : 899 / 100 * ρ ≤ ‖x - g‖ ∧ ‖x - g‖ ≤ 1001 / 100 * ρ := by
  have h1 : x - g = (1 - s₀) • x - (g - s₀ • x) := by rw [sub_smul, one_smul]; abel
  have h2 : ‖(1 - s₀) • x‖ = 1 - s₀ := by rw [norm_smul, H.norm_x, mul_one, Real.norm_of_nonneg (by linarith [H.s₀_le, H.ρ_pos])]
  have h3 := norm_sub_norm_le ((1 - s₀) • x) (g - s₀ • x)
  have h4 := norm_sub_le ((1 - s₀) • x) (g - s₀ • x)
  rw [← h1, h2] at h3 h4
  constructor <;> linarith [H.near, H.s₀_le, H.le_s₀]

/-- the direction from `g` to `x` is almost normal to the sphere -/
theorem Ent.normal (H : Ent x g s₀ ρ) : 9 / 10 * ‖x - g‖ * s₀ ≤ ⟪x - g, g⟫ := by
  have hρ := H.ρ_pos
  have hρ1 := H.ρ_le
  have hs := H.le_s₀
  have hs1 := H.s₀_le
  have hs0 : 9 / 10 ≤ s₀ := by linarith
  have h1 : x - g = (1 - s₀) • x - (g - s₀ • x) := by rw [sub_smul, one_smul]; abel
  have h2 : ⟪x, g⟫ = s₀ + ⟪x, g - s₀ • x⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, H.norm_x]; ring
  have h3 := (abs_le.1 (abs_real_inner_le_norm x (g - s₀ • x))).1
  have h4 := (abs_le.1 (abs_real_inner_le_norm (g - s₀ • x) g)).2
  rw [H.norm_x, one_mul] at h3
  rw [H.norm_g] at h4
  have h5 : ⟪x - g, g⟫ = (1 - s₀) * ⟪x, g⟫ - ⟪g - s₀ • x, g⟫ := by
    conv_lhs => rw [h1]
    rw [inner_sub_left, real_inner_smul_left]
  have h6 : ‖g - s₀ • x‖ * s₀ ≤ ρ / 100 * s₀ := mul_le_mul_of_nonneg_right H.near (by linarith)
  have h7 : (1 - s₀) * (s₀ - 1 / 1000) ≤ (1 - s₀) * ⟪x, g⟫ := mul_le_mul_of_nonneg_left (by linarith [H.near]) (by linarith)
  have h8 : ‖x - g‖ ≤ (1 - s₀) + ρ / 100 := by
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, H.norm_x, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith [H.near]
  have h9 : 9 / 10 * ‖x - g‖ * s₀ ≤ 9 / 10 * ((1 - s₀) + ρ / 100) * s₀ := by gcongr
  rw [h5]
  nlinarith

/-- **the outer cone** -/
theorem Ent.outer (H : Ent x g s₀ ρ) {z e : Space d} (he : ‖x - g‖ • e = x - g) {s : ℝ} (hs : 0 ≤ s) (hsR : s ≤ ‖x - g‖) (h1 : ‖z - (g + s • e)‖ ≤ s / 4) (h2 : ‖z - (g + s • e)‖ ≤ 2 * ρ) :
    1 / 2 * dist z g ≤ ‖z‖ - s₀ ∧ ‖z‖ ≤ 1 + 2 * ρ ∧ 3 / 4 * s ≤ ‖z - g‖ := by
  have hR : 0 < ‖x - g‖ := by linarith [H.radius.1, H.ρ_pos]
  have hs0 : 0 < s₀ := by linarith [H.le_s₀, H.ρ_le]
  have he1 : ‖e‖ = 1 := by
    have := congrArg norm he
    rw [norm_smul, norm_norm] at this
    exact (mul_eq_left₀ hR.ne').1 this
  set v := z - (g + s • e) with hv
  have hz : z - g = s • e + v := by rw [hv]; abel
  have hse : ‖s • e‖ = s := by rw [norm_smul, he1, mul_one, Real.norm_of_nonneg hs]
  have h3 : ‖z - g‖ ≤ s + ‖v‖ := by rw [hz]; exact (norm_add_le _ _).trans_eq (by rw [hse])
  have h4 : s - ‖v‖ ≤ ‖z - g‖ := by
    have := norm_sub_norm_le (s • e) (-v)
    rw [sub_neg_eq_add, norm_neg, hse, ← hz] at this; exact this
  have h5 : 9 / 10 * s₀ ≤ ⟪e, g⟫ := by
    have := H.normal
    rw [← he, real_inner_smul_left, norm_smul, he1, norm_norm, mul_one] at this
    refine le_of_mul_le_mul_left ?_ hR
    linarith
  have h6 : ⟪z, g⟫ = s₀ ^ 2 + s * ⟪e, g⟫ + ⟪v, g⟫ := by
    have : z = g + (s • e + v) := by rw [← hz]; abel
    rw [this, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, H.norm_g]; ring
  have h7 := (abs_le.1 (abs_real_inner_le_norm v g)).1
  have h8 := (abs_le.1 (abs_real_inner_le_norm z g)).2
  rw [H.norm_g] at h7 h8
  have h9 : s₀ + 9 / 10 * s - ‖v‖ ≤ ‖z‖ := by
    refine le_of_mul_le_mul_right ?_ hs0
    have := mul_le_mul_of_nonneg_left h5 hs
    nlinarith
  refine ⟨by rw [dist_eq_norm]; linarith, ?_, by linarith⟩
  have h10 : g + s • e = (1 - s / ‖x - g‖) • g + (s / ‖x - g‖) • x := by
    have h11 : s • e = (s / ‖x - g‖) • (x - g) := by rw [← he, norm_smul, norm_norm, he1, mul_one, smul_smul, div_mul_cancel₀ _ hR.ne']
    rw [h11, sub_smul, one_smul, smul_sub]; abel
  have h12 : ‖g + s • e‖ ≤ 1 := by
    have h13 : 0 ≤ s / ‖x - g‖ := by positivity
    have h14 : s / ‖x - g‖ ≤ 1 := (div_le_one hR).2 hsR
    rw [h10]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, H.norm_g, H.norm_x, Real.norm_of_nonneg h13, Real.norm_of_nonneg (by linarith), mul_one]
    have : (1 - s / ‖x - g‖) * s₀ ≤ (1 - s / ‖x - g‖) * 1 := mul_le_mul_of_nonneg_left (by linarith [H.s₀_le, H.ρ_pos]) (by linarith)
    linarith
  have h15 : ‖z‖ ≤ ‖v‖ + ‖g + s • e‖ := by
    have := norm_add_le v (g + s • e)
    rwa [show v + (g + s • e) = z by rw [hv]; abel] at this
  linarith

/-- **The exterior path.** -/
theorem ext_path (hM : Tkt.Reg M) {Good : Space d → Prop} {J : ℕ} (H : Ent x g s₀ (msh J)) {c T cE : ℝ} {a : ℕ → ℝ} (hx : Good x)
    (hpts : ∀ q, ‖q - x‖ ≤ 11 * msh J → ∃ v, ‖v - q‖ ≤ msh (J + 8) ∧ Good v)
    (hjoin : ∀ p q, ‖p‖ ≤ 2 → ‖q‖ ≤ 2 → Good p → Good q → ‖p - q‖ ≤ msh (J + 6) → intDist M (Metric.ball p (5 * msh (J + 6))) p q ≤ ENNReal.ofReal c)
    (hcone : Cones M Good g J a) (hc : 0 ≤ c) (ha : ∀ n, 0 ≤ a (J + n)) (has : Summable fun n => a (J + n)) (hcE : 1301 * c + ∑' n, a (J + n) < cE) (hT : 0 < T) (hTJ : T⁻¹ ≤ msh J) :
    ∃ α, ExtPath M Good x g s₀ (msh J) cE T α := by
  have hρ := H.ρ_pos
  have hρ1 := H.ρ_le
  obtain ⟨hR1, hR2⟩ := H.radius
  have hR : 0 < ‖x - g‖ := by linarith
  set e : Space d := ‖x - g‖⁻¹ • (x - g) with he
  have he0 : ‖x - g‖ • e = x - g := by rw [he, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  obtain ⟨y, hy⟩ := hcone e he1
  obtain ⟨hy1, hy2⟩ := tendsto_of_near he1 fun j hj => (hy j hj).1
  set F : Set (Space d) := {z | 1 / 2 * dist z g ≤ ‖z‖ - s₀ ∧ ‖z‖ ≤ 1 + 2 * msh J} with hF
  have hgF : g ∈ F := ⟨by rw [dist_self, H.norm_g]; simp, by rw [H.norm_g]; linarith [H.s₀_le]⟩
  have e8 : msh (J + 8) = msh J / 256 := by rw [msh_add]; norm_num [msh]; ring
  have e6 : msh (J + 6) = msh J / 64 := by rw [msh_add]; norm_num [msh]; ring
  -- the cone
  have hsub : ∀ j, J ≤ j → Cone g e (1 / 256) ∩ {z | msh (j + 1) / 4 ≤ ‖z - g‖ ∧ ‖z - g‖ ≤ 2 * msh j} ⊆ Off' F g (j + 1) := fun j hj z hz => by
    obtain ⟨s, h1, h2, h3⟩ := cone_coord he1 le_rfl hz.1 hz.2.2
    have h4 := msh_anti hj
    have h5 := H.outer (z := z) he0 h1 (by linarith) (by linarith) (by linarith)
    exact ⟨⟨h5.1, h5.2.1⟩, hz.2.1⟩
  -- the chain
  set st : ℝ := (‖x - g‖ - msh J) / 1300 with hst
  have hst0 : 0 ≤ st := by rw [hst]; exact div_nonneg (by linarith) (by norm_num)
  have hst1 : st ≤ msh J / 128 := by rw [hst, div_le_iff₀ (by norm_num)]; linarith
  obtain ⟨sc, hscd⟩ : ∃ sc : ℕ → ℝ, ∀ i : ℕ, sc i = ‖x - g‖ - i * st := ⟨fun i => ‖x - g‖ - i * st, fun _ => rfl⟩
  have hsc : ∀ i : ℕ, i ≤ 1300 → msh J ≤ sc i ∧ sc i ≤ ‖x - g‖ := fun i hi => by
    have h1 : (i : ℝ) ≤ 1300 := by exact_mod_cast hi
    have h2 : (i : ℝ) * st ≤ 1300 * st := mul_le_mul_of_nonneg_right h1 hst0
    have h3 : 1300 * st = ‖x - g‖ - msh J := by rw [hst]; ring
    have h4 : 0 ≤ (i : ℝ) * st := by positivity
    rw [hscd]; constructor <;> linarith
  have hseg : ∀ {s : ℝ}, msh J ≤ s → s ≤ ‖x - g‖ → ∀ {p : Space d}, ‖p - (g + s • e)‖ ≤ msh (J + 8) → ‖p‖ ≤ 2 ∧ Metric.ball p (5 * msh (J + 6)) ⊆ Off' F g J := fun {s} h1 h2 {p} hp => by
    have h3 : ∀ z, ‖z - p‖ ≤ 5 * msh (J + 6) → z ∈ Off' F g J := fun z hz => by
      have h4 : ‖z - (g + s • e)‖ ≤ ‖z - p‖ + ‖p - (g + s • e)‖ := by
        have := norm_add_le (z - p) (p - (g + s • e))
        rwa [sub_add_sub_cancel] at this
      rw [e6] at hz
      rw [e8] at hp
      have h5 := H.outer (z := z) he0 (by linarith) h2 (by linarith) (by linarith)
      exact ⟨⟨h5.1, h5.2.1⟩, by change msh J / 4 ≤ ‖z - g‖; linarith [h5.2.2]⟩
    have h6 := (h3 p (by rw [sub_self, norm_zero]; linarith [msh_pos (J + 6)])).1.2
    exact ⟨by linarith, fun z hz => h3 z (mem_ball_iff_norm.1 hz).le⟩
  have hlink : ∀ i i' : ℕ, i ≤ 1300 → i' ≤ 1300 → |sc i - sc i'| ≤ msh J / 128 → ∀ p q, ‖p - (g + sc i • e)‖ ≤ msh (J + 8) → Good p → ‖q - (g + sc i' • e)‖ ≤ msh (J + 8) → Good q →
      intDist M (Off' F g J) p q ≤ ENNReal.ofReal c := fun i i' hi hi' hii p q hp hp' hq hq' => by
    obtain ⟨h1, h2⟩ := hseg (hsc i hi).1 (hsc i hi).2 hp
    refine (Tkt.intDist_anti h2 p q).trans (hjoin p q h1 (hseg (hsc i' hi').1 (hsc i' hi').2 hq).1 hp' hq' ?_)
    have h3 : p - q = (p - (g + sc i • e)) + ((sc i - sc i') • e - (q - (g + sc i' • e))) := by rw [sub_smul]; abel
    have h4 := norm_add_le (p - (g + sc i • e)) ((sc i - sc i') • e - (q - (g + sc i' • e)))
    have h5 := norm_sub_le ((sc i - sc i') • e) (q - (g + sc i' • e))
    rw [norm_smul, he1, mul_one, Real.norm_eq_abs] at h5
    rw [h3, e6]
    rw [e8] at hp hq
    linarith
  have hch := chain (M := M) (U := Off' F g J) (R := fun i => {v | ‖v - (g + sc i • e)‖ ≤ msh (J + 8) ∧ Good v}) (c := ENNReal.ofReal c) (n := 1300)
    (fun i hi => by
      obtain ⟨v, hv⟩ := hpts (g + sc i • e) (by
        have h1 : g + sc i • e - x = -((‖x - g‖ - sc i) • e) := by rw [sub_smul, he0]; abel
        rw [h1, norm_neg, norm_smul, he1, mul_one, Real.norm_of_nonneg (by linarith [(hsc i hi).2])]
        linarith [(hsc i hi).1])
      exact ⟨v, hv⟩)
    (fun p hp q hq => hlink 0 0 (by norm_num) (by norm_num) (by rw [sub_self, abs_zero]; positivity) p q hp.1 hp.2 hq.1 hq.2)
    (fun i hi p hp q hq => hlink i (i + 1) hi.le hi (by
      have : sc i - sc (i + 1) = st := by rw [hscd, hscd]; push_cast; ring
      rw [this, abs_of_nonneg hst0]; exact hst1) p q hp.1 hp.2 hq.1 hq.2)
    x ⟨by
      have : g + sc 0 • e = x := by rw [hscd, Nat.cast_zero, zero_mul, sub_zero, he0]; abel
      rw [this, sub_self, norm_zero]; exact (msh_pos _).le, hx⟩
    (y J) ⟨by
      have : sc 1300 = msh J := by rw [hscd, hst]; push_cast; ring
      rw [this, e8]; linarith [(hy J le_rfl).1], (hy J le_rfl).2.1⟩
  have hch' : intDist M (Off' F g J) x (y J) ≤ ENNReal.ofReal (1301 * c) := hch.trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; norm_num)
  obtain ⟨R, L, h1, h2, h3, h4, h5⟩ := assemble hM hgF hy2 (by positivity : 0 ≤ 1301 * c) ha has hch' (fun n => by
    have := (hy (J + n) (Nat.le_add_right _ _)).2.2
    exact (Tkt.intDist_anti (hsub (J + n) (Nat.le_add_right _ _)) _ _).trans this) (sub_pos.2 hcE)
  obtain ⟨h6, h7⟩ := unit_path h1
  refine ⟨fun τ => R (L * τ), h6, by simpa using h2, by simpa using h3, h7.trans (ENNReal.ofReal_le_ofReal (by linarith)), fun τ hτ => ?_, fun ℓ hℓ hℓ' => ?_⟩
  · exact h1.mapsTo ⟨mul_nonneg h1.1 hτ.1, mul_le_of_le_one_right h1.1 hτ.2⟩
  · obtain ⟨n, h8, h9⟩ := exists_scale hℓ (hℓ'.trans hTJ)
    obtain ⟨τ, hτ, h10, h11⟩ := h5 n
    have hyn := hy1 (J + n) (Nat.le_add_right _ _)
    have hL : 0 < L := by
      refine h1.1.lt_of_ne fun h => ?_
      have := h2.symm.trans ((congrArg R h).trans h3)
      rw [this, sub_self, norm_zero] at hR; exact lt_irrefl _ hR
    have h12 : L * (τ / L) = τ := by field_simp
    refine ⟨τ / L, ⟨div_nonneg hτ.1 hL.le, (div_le_one hL).2 hτ.2⟩, ?_, ?_, fun τ' hτ' => ?_⟩
    · change Good (R (L * (τ / L))); rw [h12, h10]; exact (hy (J + n) (Nat.le_add_right _ _)).2.1
    · change dist (R (L * (τ / L))) g ≤ ℓ; rw [h12, h10, dist_eq_norm]; linarith
    · rw [dist_eq_norm]
      exact h9.trans (h11 _ ⟨mul_nonneg hL.le hτ'.1, (mul_le_mul_of_nonneg_left hτ'.2 hL.le).trans_eq h12⟩)

end ChargeContinuity.Q4
