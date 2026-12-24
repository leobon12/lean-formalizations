import AlmostSureLFPP.SlfMain

/-!
# B0 at the level `j`, in units

`exists_level`: for `z ∈ ℝ^d`, `r = 2^{-j}` there is one world `W'` with the kernel of `W` such that for every depth `v` (noise model: `v ≥ j`) and every normalizer `a > 0`, almost surely the level `lvl` of the pair `(D, T_ε/a_ε)`, in the units `s_D = r^{ψq}e^{ψc}`, `s_T = (a_{v-j}/a_v) r e^{ψc}`, `c = h_r(z)`,
IS the pair `(D, T_{v-j}/a_{v-j})` of `W'`. So a test (`Tst.At`) holds at `(z, 2^{-j})` at depth `v` as soon as it holds for `W'` on `A_1(0)` at depth `v - j`; the probability of the latter is that of `W` (`main_law`).
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Slf
variable {d : ℕ}

theorem pathMet_add_const (ψ k : ℝ) (φ : C(Space d, ℝ)) (p : Space d × Space d) : pathMet ψ (φ + ContinuousMap.const _ k) p = ENNReal.ofReal (Real.exp (ψ * k)) * pathMet ψ φ p :=
  (pathMet_apply ψ _ p.1 p.2).trans ((Bridges.weightedDistanceIn_add_const ψ φ.continuous k univ p.1 p.2).trans (by rw [← pathMet_apply]))

theorem dep_level (v : ℝ) (j : ℕ) : dep v = ⟨(rad j : ℝ) * (dep (v - j)).1, mul_pos (rad j).2 (dep (v - j)).2⟩ := Subtype.ext <| by
  change (2 : ℝ) ^ (-v) = 2 ^ (-(j : ℝ)) * 2 ^ (-(v - j))
  rw [← Real.rpow_add two_pos]; congr 1; ring

/-- **The path metric at the level `j`**: if `φ(z + r x) = φ'(x) + c`, `r = 2^{-j}`, then `T/s_T` at `(z,r)` is the normalized path metric of `φ'`. -/
theorem affMet_uT {ψ : ℝ} (hψ : 0 < ψ) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ) (j : ℕ) (z : Space d) {c : ℝ} {φ φ' : C(Space d, ℝ)} (h : ∀ x, φ (z + (rad j : ℝ) • x) = φ' x + c) :
    affMet (uT ψ a v j c)⁻¹ (rad j) z (pathMet ψ (nfld ψ (a (dep v)) φ)) = pathMet ψ (nfld ψ (a (dep (v - j))) φ') := by
  have h1 := ha (dep v)
  have h2 := ha (dep (v - j))
  have h3 : (0 : ℝ) < rad j := (rad j).2
  set k : ℝ := c - Real.log (a (dep v)) / ψ + Real.log (a (dep (v - j))) / ψ with hk
  rw [NonposCharge.Proofs.Apx.affMet_pathMet ψ _ (nfld ψ (a (dep (v - j))) φ' + ContinuousMap.const _ k) _ _ z fun x => by
    change φ _ - Real.log (a (dep v)) / ψ = φ' x - Real.log (a (dep (v - j))) / ψ + k
    rw [h, hk]; ring]
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  have e : Real.exp (ψ * k) = Real.exp (ψ * c) * (a (dep v))⁻¹ * a (dep (v - j)) := by
    rw [show ψ * k = ψ * c - Real.log (a (dep v)) + Real.log (a (dep (v - j))) by rw [hk]; field_simp, Real.exp_add, Real.exp_sub, Real.exp_log h1, Real.exp_log h2, div_eq_mul_inv]
  have h4 : ((((uT ψ a v j c)⁻¹ * rad j : PosReal) : ℝ)) * Real.exp (ψ * k) = 1 := by
    have h5 := Real.exp_pos (ψ * c)
    change ((uT ψ a v j c : ℝ))⁻¹ * (rad j : ℝ) * _ = 1
    rw [uT, coe_toPos (by positivity), e]
    field_simp
  rw [smulMet_apply, pathMet_add_const, ← mul_assoc, ← ENNReal.ofReal_mul ((uT ψ a v j c)⁻¹ * rad j : PosReal).2.le, h4, ENNReal.ofReal_one, one_mul]

/-- **B0 at the level `j`**; `W'` depends only on `W`, `z`, `j`. -/
theorem exists_level [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (z : Space d) (j : ℕ) : ∃ W' : World (d := d) P, W'.ker = W.ker ∧
    ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ v : ℝ, (W.ker = none ∨ (j : ℝ) ≤ v) →
      ∀ᵐ ω ∂P, lvl ψ q a v (W.M D ω) (W.T o ψ a v ω) z j (sphereAvg (W.h ω) (rad j) z) = (W'.M D ω, W'.T o ψ a (v - j) ω) := by
  obtain ⟨W', h1, -, h2, h3⟩ := self_similar hd P W z (rad j)
  refine ⟨W', h1, fun ψ q D hD o ρ₀ ho a ha v hv => ?_⟩
  have hψ : 0 < ψ := by cases hD with
    | plane h _ => exact h
    | higher h _ _ => exact h
  have hε : W.ker = none ∨ (dep (v - j)).1 ≤ 1 ∧ (rad j : ℝ) * (dep (v - j)).1 ≤ 1 := hv.imp_right fun h => by
    have h4 : (dep (v - j)).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    exact ⟨h4, (mul_le_of_le_one_left (dep (v - j)).2.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 j.cast_nonneg))).trans h4⟩
  filter_upwards [h2 o ρ₀ ho _ hε, h3 ψ q D hD] with ω h4 h5
  refine Prod.ext (ExtMetric.ext fun ⟨x, y⟩ => ?_) (affMet_uT hψ ha v j z fun x => ?_)
  · change ENNReal.ofReal ((uD ψ q j (sphereAvg (W.h ω) (rad j) z) : ℝ))⁻¹ * D (W.h ω) (z + (rad j : ℝ) • x, z + (rad j : ℝ) • y) = D (W'.h ω) (x, y)
    have h6 := (uD ψ q j (sphereAvg (W.h ω) (rad j) z)).2
    rw [h5 x y, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 h6).le]
    change ENNReal.ofReal (((uD ψ q j (sphereAvg (W.h ω) (rad j) z) : ℝ))⁻¹ * (uD ψ q j (sphereAvg (W.h ω) (rad j) z) : ℝ)) * _ = _
    rw [inv_mul_cancel₀ h6.ne', ENNReal.ofReal_one, one_mul]
  · rw [dep_level v j]; exact h4 x

end AlmostSureLFPP.Slf
