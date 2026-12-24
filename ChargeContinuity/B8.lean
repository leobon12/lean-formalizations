import ChargeContinuity.A7Skel
import ChargeContinuity.B8Core

/-!
# `StB8`: attachment, deterministic

`D` source, `E` target, both locally regular; `P` a `D`-path in a set `B` (the band). For all `k ≥ M₀`, `x ∈ B`:
* `Exits D B ε a M₀`: a `D`-path from `x` to distance `2^{-k}`, inside the ball of this radius, costs `≥ e^{-εk} a_k(x)`;
* `Links E B Π v ℓ M₀`: `v_k(x)`, `v_{k+1}(x)` are joined in `B̄(x, Π(k)2^{-k})` at `E`-cost `≤ ℓ_k(x)`.

`attach`: with `ℓ_k ≤ Λ_k a_k`, `2·2^{-M₀} ≤ c₀` and a 1-Lipschitz `f` which covers on `P` an interval of length `c₀`, there is a point `p` of `P` with
`Σ_{k≥M₀} ℓ_k(p) ≤ (2/c₀) len_D(P) Σ_{k≥M₀} 2^{-k}e^{εk}Λ_k`, and `v_{M₀}(p)` is `E`-joined to `p` at this cost inside `B̄(p,ρ)`, if `Π(k)2^{-k} ≤ ρ` for `k ≥ M₀`.
The sums are in `[0,∞]`. `attach_coord`, `attach_norm`: the heights used in the proof. `attach_arm`: for an arm of a band, round or cubic, with real sums. `exists_tail_le`: the sum is small for large `M₀`.
No measurability of `a_k`, `ℓ_k` is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel (Sh gau cband IsPath IsArm msh msh_pos)
open scoped ENNReal

namespace ChargeContinuity.B8
variable {d : ℕ} {D E : ExtMetric (Space d)} {B : Set (Space d)}

/-- **Exits.** For `k ≥ M₀` and `x ∈ B`: a `D`-path from `x` to the sphere of radius `2^{-k}` about `x`, inside the closed ball, costs at least `e^{-εk} a_k(x)`. -/
def Exits (D : ExtMetric (Space d)) (B : Set (Space d)) (ε : ℝ) (a : ℕ → Space d → ℝ) (M₀ : ℕ) : Prop :=
  ∀ k, M₀ ≤ k → ∀ x ∈ B, ∀ (Q : ℝ → Space d) (s t : ℝ), IsPath D Q s t → Q s = x → MapsTo Q (Icc s t) (Metric.closedBall x (msh k)) → dist (Q t) x = msh k →
    ENNReal.ofReal (Real.exp (-(ε * k)) * a k x) ≤ D.len Q s t

/-- **Links.** For `k ≥ M₀` and `x ∈ B`: `v_k(x)` and `v_{k+1}(x)` are joined at `E`-cost `≤ ℓ_k(x)` within `Π(k) 2^{-k}` of `x`. -/
def Links (E : ExtMetric (Space d)) (B : Set (Space d)) (Pi : ℕ → ℝ) (v : ℕ → Space d → Space d) (ℓ : ℕ → Space d → ℝ) (M₀ : ℕ) : Prop :=
  ∀ k, M₀ ≤ k → ∀ x ∈ B, intDist E (Metric.closedBall x (Pi k * msh k)) (v k x) (v (k + 1) x) ≤ ENNReal.ofReal (ℓ k x)

theorem Exits.mono {ε : ℝ} {a : ℕ → Space d → ℝ} {M₀ M₁ : ℕ} {B' : Set (Space d)} (h : Exits D B ε a M₀) (hM : M₀ ≤ M₁) (hB : B' ⊆ B) : Exits D B' ε a M₁ :=
  fun k hk x hx => h k (hM.trans hk) x (hB hx)

theorem Links.mono {Pi : ℕ → ℝ} {v : ℕ → Space d → Space d} {ℓ : ℕ → Space d → ℝ} {M₀ M₁ : ℕ} {B' : Set (Space d)} (h : Links E B Pi v ℓ M₀) (hM : M₀ ≤ M₁) (hB : B' ⊆ B) :
    Links E B' Pi v ℓ M₁ := fun k hk x hx => h k (hM.trans hk) x (hB hx)

theorem msh_anti {k m : ℕ} (h : k ≤ m) : msh m ≤ msh k := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- **`StB8`.** The height `f` is any 1-Lipschitz function. -/
theorem attach (hD : Reg D) (hE : Reg E) {ε c₀ ρ : ℝ} {M₀ : ℕ} (hc : 0 < c₀) (hM : 2 * msh M₀ ≤ c₀) {a ℓ : ℕ → Space d → ℝ} {Λ Pi : ℕ → ℝ} {v : ℕ → Space d → Space d}
    (ha : ∀ k, M₀ ≤ k → ∀ x ∈ B, 0 ≤ a k x) (hℓ : ∀ k, M₀ ≤ k → ∀ x ∈ B, ℓ k x ≤ Λ k * a k x) (hexit : Exits D B ε a M₀) (hlink : Links E B Pi v ℓ M₀)
    (hPi : Tendsto (fun k => Pi k * msh k) atTop (𝓝 0)) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, M₀ ≤ k → Pi k * msh k ≤ ρ)
    {P : ℝ → Space d} {u w : ℝ} (hP : IsPath D P u w) (hPB : MapsTo P (Icc u w) B) {f : Space d → ℝ} (hf : LipschitzWith 1 f) {α : ℝ} (hcov : Icc α (α + c₀) ⊆ (fun s => f (P s)) '' Icc u w) :
    ∃ s ∈ Icc u w, ∑' k, ENNReal.ofReal (ℓ (M₀ + k) (P s)) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ∧
      intDist E (Metric.closedBall (P s) ρ) (v M₀ (P s)) (P s) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) := by
  obtain ⟨s₁, h₁, e₁⟩ := hcov (left_mem_Icc.2 (by linarith))
  obtain ⟨s₂, h₂, e₂⟩ := hcov (right_mem_Icc.2 (by linarith))
  obtain ⟨s, hs, h⟩ := exists_point hD hP.curve hP.finite hf hc h₁ h₂ (by simp only at e₁ e₂; rw [e₁, e₂]) (δ := fun k => msh (M₀ + k)) (fun k => msh_pos _)
    (fun k => by linarith [msh_anti (Nat.le_add_right M₀ k)]) (low := fun k x => ENNReal.ofReal (Real.exp (-(ε * (M₀ + k : ℕ))) * a (M₀ + k) x))
    (fun k s hs t ht h1 h2 => hexit (M₀ + k) (Nat.le_add_right _ _) (P s) (hPB hs) P s t (A7.isPath_sub hP hs.1 ht.1 ht.2) rfl h1 h2)
    (fun k => ENNReal.ofReal (Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)))
  have hsum : ∑' k, ENNReal.ofReal (ℓ (M₀ + k) (P s)) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) := by
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans (h.trans_eq ?_)
    · have h0 := ha (M₀ + k) (Nat.le_add_right _ _) _ (hPB hs)
      rw [← ENNReal.ofReal_mul' (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hℓ (M₀ + k) (Nat.le_add_right _ _) _ (hPB hs)).trans_eq ?_)
      rw [Real.exp_neg]; field_simp
    · congr 1; refine tsum_congr fun k => ?_
      rw [← ENNReal.ofReal_mul' (msh_pos _).le]; congr 1; ring
  refine ⟨s, hs, hsum, le_trans ?_ hsum⟩
  exact intDist_le_links hE (q := fun k => v (M₀ + k) (P s)) (η := fun k => Pi (M₀ + k) * msh (M₀ + k)) (Metric.mem_closedBall_self hρ0)
    ((hPi.comp (tendsto_add_atTop_nat M₀)).congr fun k => by rw [Function.comp_apply, add_comm]) (fun k => Metric.closedBall_subset_closedBall (hρ _ (Nat.le_add_right _ _)))
    fun k => hlink (M₀ + k) (Nat.le_add_right _ _) (P s) (hPB hs)

/-! ### The heights -/

theorem lipschitz_coord (j : Fin d) : LipschitzWith 1 fun x : Space d => x j :=
  LipschitzWith.of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (x - y) j

theorem lipschitz_gau (σ : Sh) (z : Space d) : LipschitzWith 1 fun x => gau σ (x - z) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm x y]
  cases σ
  · exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← WithLp.ofLp_sub, sub_sub_sub_cancel_right]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => PiLp.norm_apply_le (x - y) j

section Route
variable {ε c₀ ρ : ℝ} {M₀ : ℕ} {a ℓ : ℕ → Space d → ℝ} {Λ Pi : ℕ → ℝ} {v : ℕ → Space d → Space d} {P : ℝ → Space d} {u w : ℝ}

/-- `StB8` if the `j`-th coordinate of `P` covers an interval of length `c₀` -/
theorem attach_coord (hD : Reg D) (hE : Reg E) (hc : 0 < c₀) (hM : 2 * msh M₀ ≤ c₀)
    (ha : ∀ k, M₀ ≤ k → ∀ x ∈ B, 0 ≤ a k x) (hℓ : ∀ k, M₀ ≤ k → ∀ x ∈ B, ℓ k x ≤ Λ k * a k x) (hexit : Exits D B ε a M₀) (hlink : Links E B Pi v ℓ M₀)
    (hPi : Tendsto (fun k => Pi k * msh k) atTop (𝓝 0)) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, M₀ ≤ k → Pi k * msh k ≤ ρ)
    (hP : IsPath D P u w) (hPB : MapsTo P (Icc u w) B) (j : Fin d) {α : ℝ} (hcov : Icc α (α + c₀) ⊆ (fun s => P s j) '' Icc u w) :
    ∃ s ∈ Icc u w, ∑' k, ENNReal.ofReal (ℓ (M₀ + k) (P s)) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ∧
      intDist E (Metric.closedBall (P s) ρ) (v M₀ (P s)) (P s) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) :=
  attach hD hE hc hM ha hℓ hexit hlink hPi hρ0 hρ hP hPB (lipschitz_coord j) hcov

/-- `StB8` if `|· - z|` (Euclidean or maximum norm) covers on `P` an interval of length `c₀` -/
theorem attach_norm (hD : Reg D) (hE : Reg E) (hc : 0 < c₀) (hM : 2 * msh M₀ ≤ c₀)
    (ha : ∀ k, M₀ ≤ k → ∀ x ∈ B, 0 ≤ a k x) (hℓ : ∀ k, M₀ ≤ k → ∀ x ∈ B, ℓ k x ≤ Λ k * a k x) (hexit : Exits D B ε a M₀) (hlink : Links E B Pi v ℓ M₀)
    (hPi : Tendsto (fun k => Pi k * msh k) atTop (𝓝 0)) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, M₀ ≤ k → Pi k * msh k ≤ ρ)
    (hP : IsPath D P u w) (hPB : MapsTo P (Icc u w) B) (σ : Sh) (z : Space d) {α : ℝ} (hcov : Icc α (α + c₀) ⊆ (fun s => gau σ (P s - z)) '' Icc u w) :
    ∃ s ∈ Icc u w, ∑' k, ENNReal.ofReal (ℓ (M₀ + k) (P s)) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ∧
      intDist E (Metric.closedBall (P s) ρ) (v M₀ (P s)) (P s) ≤ ENNReal.ofReal (2 / c₀) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) :=
  attach hD hE hc hM ha hℓ hexit hlink hPi hρ0 hρ hP hPB (lipschitz_gau σ z) hcov

/-- an arm of a band covers all its radii -/
theorem arm_covers (hD : Reg D) {σ : Sh} {z : Space d} {r r₁ r₂ : ℝ} (hP : IsArm σ D z r r₁ r₂ P u w) : Icc (r * r₁) (r * r₂) ⊆ (fun s => gau σ (P s - z)) '' Icc u w := by
  have hc : ContinuousOn (fun s => gau σ (P s - z)) (Icc u w) := (A7.continuous_gau σ z).comp_continuousOn (NonposCharge.Proofs.isCurve_continuousOn hD hP.curve)
  rcases hP.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact intermediate_value_Icc hP.curve.1 hc
  · rw [← h1, ← h2]; exact intermediate_value_Icc' hP.curve.1 hc

/-- **`StB8` for an arm of a band**, round or cubic, in either direction, with the real sum `T ≥ Σ_{k ≥ M₀} 2^{-k}e^{εk}Λ_k`: some point `p` of the arm is joined to `v_{M₀}(p)` in `B̄(p,ρ)` at `E`-cost `≤ (2T/(r r₂ - r r₁)) len_D(P)`. -/
theorem attach_arm (hD : Reg D) (hE : Reg E) {σ : Sh} {z : Space d} {r r₁ r₂ : ℝ} (hr : r * r₁ < r * r₂) (hM : 2 * msh M₀ ≤ r * r₂ - r * r₁)
    (ha : ∀ k, M₀ ≤ k → ∀ x ∈ cband σ z r r₁ r₂, 0 ≤ a k x) (hℓ : ∀ k, M₀ ≤ k → ∀ x ∈ cband σ z r r₁ r₂, ℓ k x ≤ Λ k * a k x)
    (hexit : Exits D (cband σ z r r₁ r₂) ε a M₀) (hlink : Links E (cband σ z r r₁ r₂) Pi v ℓ M₀)
    (hPi : Tendsto (fun k => Pi k * msh k) atTop (𝓝 0)) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, M₀ ≤ k → Pi k * msh k ≤ ρ)
    (hΛ : ∀ k, M₀ ≤ k → 0 ≤ Λ k) (hs : Summable fun k : ℕ => msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) {T : ℝ} (hT : ∑' k : ℕ, msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k) ≤ T)
    (hP : IsArm σ D z r r₁ r₂ P u w) :
    ∃ s ∈ Icc u w, ∑' k, ENNReal.ofReal (ℓ (M₀ + k) (P s)) ≤ ENNReal.ofReal (2 * T / (r * r₂ - r * r₁)) * D.len P u w ∧
      intDist E (Metric.closedBall (P s) ρ) (v M₀ (P s)) (P s) ≤ ENNReal.ofReal (2 * T / (r * r₂ - r * r₁)) * D.len P u w := by
  have hc : 0 < r * r₂ - r * r₁ := sub_pos.2 hr
  have hle : ENNReal.ofReal (2 / (r * r₂ - r * r₁)) * D.len P u w * ∑' k, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ≤
      ENNReal.ofReal (2 * T / (r * r₂ - r * r₁)) * D.len P u w := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (mul_nonneg (msh_pos _).le (Real.exp_pos _).le) (hΛ _ (Nat.le_add_right _ _))) hs, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    calc _ ≤ 2 / (r * r₂ - r * r₁) * T := by gcongr
      _ = _ := by ring
  obtain ⟨s, h, h1, h2⟩ := attach_norm hD hE hc hM ha hℓ hexit hlink hPi hρ0 hρ hP.toIsPath hP.mapsTo σ z (α := r * r₁) (by rw [add_sub_cancel]; exact arm_covers hD hP)
  exact ⟨s, h, h1.trans hle, h2.trans hle⟩
end Route

/-! ### The tail of the sum -/

/-- For `Λ_k ≤ R e^{λk}` with `ε + λ < log 2`: the sum converges, and for every `η > 0` it is `≤ R η` for all large `M₀`, uniformly in `R` and `Λ`. -/
theorem exists_tail_le {ε lam : ℝ} (h : ε + lam < Real.log 2) {η : ℝ} (hη : 0 < η) : ∃ M₁ : ℕ, ∀ M₀, M₁ ≤ M₀ → ∀ (R : ℝ) (Λ : ℕ → ℝ), (∀ k, M₀ ≤ k → 0 ≤ Λ k) → (∀ k, M₀ ≤ k → Λ k ≤ R * Real.exp (lam * k)) →
    (Summable fun k : ℕ => msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ∧ ∑' k : ℕ, msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k) ≤ R * η := by
  set q := Real.exp (ε + lam - Real.log 2) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have hterm : ∀ k : ℕ, msh k * Real.exp (ε * k) * Real.exp (lam * k) = q ^ k := fun k => by
    rw [hq, ← Real.exp_nat_mul, show (k : ℝ) * (ε + lam - Real.log 2) = k * -Real.log 2 + ε * k + lam * k by ring, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]; rfl
  have hlim : Tendsto (fun M : ℕ => q ^ M * (1 - q)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (1 - q)⁻¹
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hη))
  refine ⟨M₁, fun M₀ hM R Λ hΛ hR => ?_⟩
  have hR0 : 0 ≤ R := nonneg_of_mul_nonneg_left ((hΛ M₀ le_rfl).trans (hR M₀ le_rfl)) (Real.exp_pos _)
  have hle : ∀ k : ℕ, msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k) ≤ R * (q ^ M₀ * q ^ k) := fun k => by
    rw [← pow_add, ← hterm (M₀ + k)]
    calc _ ≤ msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * (R * Real.exp (lam * (M₀ + k : ℕ))) :=
          mul_le_mul_of_nonneg_left (hR _ (Nat.le_add_right _ _)) (mul_nonneg (msh_pos _).le (Real.exp_pos _).le)
      _ = _ := by ring
  have hg : HasSum (fun k : ℕ => R * (q ^ M₀ * q ^ k)) (R * (q ^ M₀ * (1 - q)⁻¹)) := ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left _).mul_left _
  have hs : Summable fun k : ℕ => msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k) :=
    hg.summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (msh_pos _).le (Real.exp_pos _).le) (hΛ _ (Nat.le_add_right _ _))) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hg.summable).trans (by rw [hg.tsum_eq]; gcongr; exact (hM₁ M₀ hM).le)⟩

/-! ### Tests of the statement -/

/-- `v_k(x) = x`, `a_k = ℓ_k = 2^{-k}`, `ε = 0`, `Λ = 1`, a metric above the Euclidean one: all hypotheses hold, and the conclusion says `len_D(P) ≥ c₀/2`. The truth is `≥ c₀`: the constant is right up to the factor 2. -/
example (hD : Reg D) (hge : ∀ x y, ENNReal.ofReal (dist x y) ≤ D (x, y)) {c₀ : ℝ} (hc : 0 < c₀) {M₀ : ℕ} (hM : 2 * msh M₀ ≤ c₀) {P : ℝ → Space d} {u w : ℝ} (hP : IsPath D P u w) (j : Fin d) {α : ℝ}
    (hcov : Icc α (α + c₀) ⊆ (fun s => P s j) '' Icc u w) : ENNReal.ofReal (c₀ / 2) ≤ D.len P u w := by
  obtain ⟨s, -, h, -⟩ := attach_coord (B := univ) (ε := 0) (ρ := 1) (a := fun k _ => msh k) (ℓ := fun k _ => msh k) (Λ := fun _ => 1) (Pi := fun _ => 1) (v := fun _ x => x) hD hD hc hM
    (fun k _ _ _ => (msh_pos k).le) (fun k _ _ _ => by rw [one_mul])
    (fun k _ x _ Q s t hQ h0 _ h1 => by
      rw [zero_mul, neg_zero, Real.exp_zero, one_mul]; change ENNReal.ofReal (msh k) ≤ _; rw [← h1, dist_comm, ← h0]; exact (hge _ _).trans (D.le_len Q hQ.curve.1))
    (fun k _ x _ => by rw [Tkt.intDist_self (Metric.mem_closedBall_self (mul_nonneg zero_le_one (msh_pos k).le))]; exact zero_le)
    (by simpa [msh] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)) zero_le_one (fun k _ => by rw [one_mul]; exact Skel.msh_le_one k) hP (mapsTo_univ _ _) j hcov
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  have hsm : Summable fun k : ℕ => msh (M₀ + k) := by
    simp only [msh, pow_add]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hpos : 0 < ∑' k, msh (M₀ + k) := hsm.tsum_pos (fun k => (msh_pos _).le) 0 (msh_pos _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (msh_pos _).le) hsm] at h
  have h1 : 1 ≤ ENNReal.ofReal (2 / c₀) * D.len P u w := by
    by_contra h2
    refine absurd h (not_le.2 ?_)
    calc _ < 1 * ENNReal.ofReal (∑' k, msh (M₀ + k)) := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top (not_le.1 h2)
      _ = _ := one_mul _
  calc ENNReal.ofReal (c₀ / 2) ≤ ENNReal.ofReal (c₀ / 2) * (ENNReal.ofReal (2 / c₀) * D.len P u w) := le_mul_of_one_le_right' h1
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show c₀ / 2 * (2 / c₀) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

end ChargeContinuity.B8
