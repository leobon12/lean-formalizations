import ChargeContinuity.SkelRJoin5
import ChargeContinuity.SkelRNum2

/-!
# The derivation of `StR8`: the good event implies `𝓗(c' - 1/Y)`

`det_final`: one field `g`. If `𝓗(c' - 1/Y)` fails, `StR1` gives a pair `j`; the chosen geodesic is `sel j g`; `StR2` gives a bin `j'` with a large set of supplied sites; `det_count` (`StR3`, `StR4`, `StR2b`, `StR7b`) gives a large count, against `g7`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

theorem le_of_add_small {A B E s : ℝ≥0∞} (hB : B ≠ ∞) (h : A + B ≤ E + s) (hs : s ≤ B) : A ≤ E :=
  (ENNReal.add_le_add_iff_right hB).1 (h.trans (add_le_add_right hs E))

/-- **(7.9)** from the conclusion of `StR1` -/
theorem bad_of {D₀ E₀ : ℝ≥0∞} {c' Γ y d₁ C₀ σ U : ℝ} (h1 : ENNReal.ofReal d₁ ≤ D₀) (hU : D₀ ≤ ENNReal.ofReal U) (hΓ : Γ ≤ 1) (hc : 1 ≤ c') (hc' : c' ≤ C₀) (hy : 0 ≤ y) (hyΓ : y ≤ Γ) (hσ : 0 ≤ σ) (habs : (1 + C₀) * σ ≤ (Γ - y) * d₁)
    (h : ENNReal.ofReal (c' - y) * D₀ ≤ E₀ + ENNReal.ofReal ((1 + (c' - y)) * σ)) : ENNReal.ofReal (c' - Γ) * D₀ ≤ E₀ := by
  have hD : D₀ ≠ ∞ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_of_add_small (B := ENNReal.ofReal (Γ - y) * D₀) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) (s := ENNReal.ofReal ((1 + (c' - y)) * σ)) ?_ ?_
  · rwa [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith), sub_add_sub_cancel]
  · calc ENNReal.ofReal ((1 + (c' - y)) * σ) ≤ ENNReal.ofReal ((Γ - y) * d₁) := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (by linarith) hσ).trans habs)
      _ = ENNReal.ofReal (Γ - y) * ENNReal.ofReal d₁ := ENNReal.ofReal_mul (by linarith)
      _ ≤ _ := by gcongr

/-- the numbers of the count for one bin -/
def mkq (t s c' B₁ M v Y₂ Y : ℝ) (F : Fix) (r u : ℝ) (k n : ℕ) : Cnt := ⟨t, s, c', Gam B₁ M v Y₂ n, 1 / Y, M + 1, F.g₀, 2 * F.A₀ / (1 / Y₂), v, 1 / Y₂, r, u, k⟩

variable {d : ℕ}

open scoped Classical in
theorem det_final {D : ℝ → Distr d → LSCMetric (Space d)} {w₀ : Space d → ℝ} {φ : PinDensity (Space d)} {χ : ℝ → ℝ} {a b M p C₀ d₁ D₂ θ' B₁ D₃ c₁ C C₁ c ζ v Y₂ Y A δ H k₀ t s c' M₂ : ℝ} {F : Fix} {k n m₀ m nb : ℕ} {g : Distr d}
    (N : Nums M p C₀ F d₁ D₂ θ' B₁ c₁ C C₁ c ζ v Y₂ Y k n m₀) (hFU : F.U₀ = M + 1) (hFA : 1 ≤ F.A₀) (hFa : 0 < F.a₀) (hFg : 0 < F.g₀) (hc₁ : 0 < c₁) (hA : 2 ≤ A) (hn10 : 10 ≤ n) (hk : 1 ≤ k) (hv0 : 0 < v) (hv1 : v < 1 / 100) (hY₂ : 1 ≤ Y₂) (hY0 : 0 < Y) (hY1 : 1 / Y ≤ 1)
    (ht : t ∈ Icc a b) (hc'1 : 1 + 24 * v ≤ c') (hc'2 : c' ≤ C₀) (hδ : 1 / Y ≤ δ) (hH : H ≤ Y) (hk₀ : k₀ ≤ Y) {𝓛 : Finset C(Space d, ℝ)} (hL : IsList a b (1 / Y₂) M₂ 𝓛)
    {X Yp : Fin m → Distr d → Space d} (hcol : ∀ j g, Collars (X j g) (Yp j g)) {sel : Fin m → Distr d → ℝ → Space d} {i : Fin nb → ℕ} {u : Fin nb → ℝ} {cen : Fin nb → Finset (Space d)} (hbin : ∀ j, IsBin A B₁ θ' D₃ C n (i j) (u j) (cen j))
    (a4 : ∀ (F : Fix) (v bv lam M ρ r u : ℝ) (𝓛 : Finset C(Space d, ℝ)) (P : ℝ → Space d) (u₁ u₂ : ℝ) (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)),
      0 < v → v < 1 / 100 → 0 ≤ bv → 0 < lam → IsList a b lam M 𝓛 → 0 ≤ F.A₀ → 0 < F.g₀ → 0 < r → 12 * r ≤ ρ → ρ ≤ 1 / 20 → 0 < u →
      IsMin (dz D t g) w₀ (annA d) P u₁ u₂ → Collars (P u₁) (P u₂) → wlen (dz D t g) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀ → Legal ρ r P u₁ u₂ 𝒮 →
      (∀ z ∈ 𝒮, lab z ∈ 𝓛 ∧ IsSup (dm D t g) (dm D s g) w₀ F v bv ρ r u P u₁ u₂ z (lab z)) → Del D w₀ t s g F v bv lam r u (P u₁) (P u₂) 𝒮 lab)
    (a5 : ∀ j, wdist (dz D t g) w₀ (annA d) (X j g) (Yp j g) ≠ ∞ → IsMin (dz D t g) w₀ (annA d) (sel j g) 0 1 ∧ sel j g 0 = X j g ∧ sel j g 1 = Yp j g)
    (a8 : ∀ j j' Z, IsLbl (rad A (i j')) Z → Z ⊆ cen j' ×ˢ 𝓛 → SelOk D w₀ t (X j) (Yp j) (sel j) g (fsum Z (rad A (i j'))))
    (g0 : GTest (dz D t g) (dz D s g) w₀ (clsR φ g (chg χ t) (1 / Y) Y Y) c' (1 / Y) (2 * (M + 1)))
    (g1 : ∀ b' : ℝ, 0 ≤ b' → ¬ HTest (dz D t g) (dz D s g) M b' → ∃ j, X j g ∈ clsR φ g (chg χ t) δ H k₀ ∧ Yp j g ∈ clsR φ g (chg χ t) δ H k₀ ∧ ENNReal.ofReal d₁ ≤ wdist (dz D t g) w₀ (annA d) (X j g) (Yp j g) ∧ wdist (dz D t g) w₀ (annA d) (X j g) (Yp j g) ≤ ENNReal.ofReal (M + 1) ∧
      ENNReal.ofReal b' * wdist (dz D t g) w₀ (annA d) (X j g) (Yp j g) ≤ wdist (dz D s g) w₀ (annA d) (X j g) (Yp j g) + ENNReal.ofReal ((1 + b') * (2 : ℝ) ^ (-((B₁ + 1) * n))))
    (g2 : ∀ (P : ℝ → Space d) (u₁ u₂ : ℝ), IsMin (dz D t g) w₀ (annA d) P u₁ u₂ → Collars (P u₁) (P u₂) → wlen (dz D t g) w₀ P u₁ u₂ ≤ ENNReal.ofReal (M + 1) →
      ∃ (j : Fin nb) (𝒩 : Finset (Space d)), 𝒩 ⊆ cen j ∧ c₁ / (1 + n) ^ 2 ≤ 𝒩.card * u j ∧ ∀ z ∈ 𝒩, ∃ f ∈ 𝓛, IsSup (dm D t g) (dm D s g) w₀ F v (1 / Y₂) (Skel.rho A n) (rad A (i j)) (u j) P u₁ u₂ z f)
    (g3 : ∀ (P : ℝ → Space d) (u₁ u₂ : ℝ), IsMin (dz D t g) w₀ (annA d) P u₁ u₂ → Collars (P u₁) (P u₂) → wlen (dz D t g) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀ → ∀ (i : ℕ) (u : ℝ) (𝒩 : Finset (Space d)), n ≤ i → i ≤ 2 * n → 0 < u → u ≤ (2 : ℝ) ^ (-(θ' * n)) →
      IsCnd (dz D t g) F (rad A i) u P u₁ u₂ 𝒩 → c₁ / (1 + n) ^ 2 ≤ 𝒩.card * u → 2 * k ≤ 𝒩.card ∧ 𝒩.card.choose k ≤ 2 * ((𝒩.powersetCard k).filter fun 𝒮 => Legal (Skel.rho A n) (rad A i) P u₁ u₂ 𝒮).card)
    (g2b : Cls D w₀ t g Y₂ (M + 1) (clsR φ g (chg χ t) (1 / Y) Y Y))
    (g7 : ∀ j j', cnt (cen j') 𝓛 (rad A (i j')) (u j') m₀ k (fun Z => AZ (mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) D w₀ (fun g => clsR φ g (chg χ t) (1 / Y) Y Y) (X j) (Yp j) (sel j) Z g) < Thr c₁ k n) :
    HTest (dz D t g) (dz D s g) M (c' - 1 / Y) := by
  by_contra hno
  have hY₂0 : 0 < Y₂ := by linarith
  have hY'0 : 0 < 1 / Y := by positivity
  obtain ⟨j, hx1, hy1, hdj, hcost, hbad⟩ := g1 (c' - 1 / Y) (by linarith) hno
  obtain ⟨s1, s2, s3⟩ := a5 j (hcost.trans_lt ENNReal.ofReal_lt_top).ne
  have hcolP : Collars (sel j g 0) (sel j g 1) := by rw [s2, s3]; exact hcol j g
  have hlen : wlen (dz D t g) w₀ (sel j g) 0 1 ≤ ENNReal.ofReal (M + 1) := by rw [s1.eq, s2, s3]; exact hcost
  obtain ⟨j', 𝒩, h𝒩, hN, hsup⟩ := g2 _ 0 1 s1 hcolP hlen
  obtain ⟨r0, r1, r2, r3⟩ := radii hA hn10 (hbin j').depth.1
  have hu0 : 0 < u j' := lt_of_lt_of_le (by positivity) (hbin j').unit_ge
  have hinvl : (1 / Y₂)⁻¹ = Y₂ := by rw [one_div, inv_inv]
  have hbad' := bad_of hdj hcost N.gam_le (by linarith) hc'2 hY'0.le N.eps_gam (by positivity) N.absorb hbad
  refine absurd (det_count (q := mkq t s c' B₁ M v Y₂ Y F (rad A (i j')) (u j') k n) (F := F) (lam := 1 / Y₂) (ρ := Skel.rho A n) (Rc := fun g => clsR φ g (chg χ t) (1 / Y) Y Y) (X := X j) (Y := Yp j) (sel := sel j) (m₀ := m₀) ⟨hFU.symm, rfl, rfl⟩ ht r0 r2 (by positivity)
    ((div_le_one hY₂0).2 hY₂) hL (by linarith) hFa.le (hbin j').shell (hbin j').apart h𝒩 s1 s2 s3 (by rw [hFU]; exact hcost) (hcol j g) hsup (fun hcnd => g3 _ 0 1 s1 hcolP (by rw [hFU]; exact hlen) (i j') (u j') 𝒩 (hbin j').depth.1 (hbin j').depth.2 hu0 (hbin j').unit_le hcnd hN)
    (fun 𝒮 lab hleg hl => a4 F v (1 / Y₂) (1 / Y₂) M₂ (Skel.rho A n) (rad A (i j')) (u j') 𝓛 _ 0 1 𝒮 lab hv0 hv1 (by positivity) (by positivity) hL (by linarith) hFg r0 r1 r2 hu0 s1 hcolP (by rw [hFU]; exact hlen) hleg hl)
    (by rw [hinvl, hFU]; exact g2b) (a8 j j') g0 (clsR_mono hδ hH hk₀ hx1) (clsR_mono hδ hH hk₀ hy1) hbad' N.m₀_le hk hu0.le (by positivity) N.w_le hN) (not_le.2 (g7 j j'))

end ChargeContinuity.SkelR
