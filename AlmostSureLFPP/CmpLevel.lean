import AlmostSureLFPP.SkelB3
import AlmostSureLFPP.SkelJ1

/-!
# Step B6, first part: one level, deterministic

`Lev F G z r ρ τ c`: the hypotheses `JoinAt` and `StartAt` of J2 at `(z,r)` with the constants `ρ, τ, c`.
`lev_of`: they follow from `Tau`, `Start` for the metrics in the coordinates and units of the level, if the crossing cost of `F` is at least `1/Λ` in its unit; the constant `H` is absorbed: `c = H(1+Λ)·κ`, `κ` the ratio of the units.
`lev_of_test`: the test `pkg ∧ tau` at `(z,2^{-j})` gives `Lev` in both directions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Cmp
variable {d : ℕ}

/-- the joining and the start hypothesis of J2 at `(z,r)` -/
def Lev (F G : ExtMetric (Space d)) (z : Space d) (r ρ τ c : ℝ) : Prop := JoinAt F G z r ρ τ c ∧ StartAt F G z r ρ c

theorem Lev.mono {F G : ExtMetric (Space d)} {z : Space d} {r ρ ρ' τ c c' : ℝ} (h : Lev F G z r ρ τ c) (hρ : ρ ≤ ρ') (hc : c ≤ c') : Lev F G z r ρ' τ c' :=
  ⟨fun P a b A a' b' h1 h2 => ((intSetDist_mono_right _ _ _ (nb_mono hρ Subset.rfl)).trans (h.1 P a b A a' b' h1 h2)).trans (by gcongr),
    fun P a b h1 => ((intSetDist_mono_right _ _ _ (nb_mono hρ Subset.rfl)).trans (h.2 P a b h1)).trans (by gcongr)⟩

section
variable {F G : ExtMetric (Space d)} {c c' r : PosReal} {z : Space d}

theorem affE_zero : affE r z 0 = z := by rw [affE_apply, smul_zero, add_zero]

theorem image_obox (t : ℝ) (w : Space d) : affE r z '' obox w t = obox (affE r z w) (r * t) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE r z).surjective y
  rw [(affE r z).injective.mem_set_image, Skel.affE_mem_obox]

theorem image_cbox (t : ℝ) (w : Space d) : affE r z '' cbox w t = cbox (affE r z w) (r * t) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE r z).surjective y
  rw [(affE r z).injective.mem_set_image, Skel.affE_mem_cbox]

/-- an arm of `A_r(z)` in the coordinates of the level -/
theorem arm_back {P : ℝ → Space d} {a b : ℝ} (h : IsArm F z r P a b) : IsArm (affMet c r z F) 0 1 ((affE r z).symm ∘ P) a b := by
  rw [isArm_aff, symm_comp, affE_zero, mul_one]; exact h

theorem len_back (P : ℝ → Space d) (a b : ℝ) : (affMet c r z F).len ((affE r z).symm ∘ P) a b = ENNReal.ofReal c * F.len P a b := by
  rw [affMet_len, symm_comp]

/-- an arm is at least as long as the crossing cost -/
theorem arm_ge {Λ : ℝ} (h : ENNReal.ofReal Λ⁻¹ ≤ intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2)) {P : ℝ → Space d} {a b : ℝ} (hP : IsArm F 0 1 P a b) : ENNReal.ofReal Λ⁻¹ ≤ F.len P a b :=
  h.trans ((Bind.intSetDist_le hP.left (by simpa using hP.right)).trans (NonposCharge.Proofs.intDist_le_len hP.curve hP.mapsTo))

theorem absorb {Λ H : ℝ} (hΛ : 0 < Λ) (hH : 0 < H) {l : ℝ≥0∞} (h : ENNReal.ofReal Λ⁻¹ ≤ l) : ENNReal.ofReal H + ENNReal.ofReal H * l ≤ ENNReal.ofReal (H * (1 + Λ)) * l := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Λ * l := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal Λ * ENNReal.ofReal Λ⁻¹ := by rw [← ENNReal.ofReal_mul hΛ.le, mul_inv_cancel₀ hΛ.ne', ENNReal.ofReal_one]
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal H + ENNReal.ofReal H * l ≤ ENNReal.ofReal H * (ENNReal.ofReal Λ * l) + ENNReal.ofReal H * l := by gcongr; exact le_mul_of_one_le_right' h1
    _ = _ := by rw [ENNReal.ofReal_mul hH.le, ENNReal.ofReal_add zero_le_one hΛ.le, ENNReal.ofReal_one]; ring

theorem unit_eq {k κ : ℝ} (hκ : (c : ℝ) / c' = κ) (l : ℝ≥0∞) : ENNReal.ofReal k * (ENNReal.ofReal c * l) = ENNReal.ofReal c' * (ENNReal.ofReal (k * κ) * l) := by
  have h1 : (0 : ℝ) < c := c.2
  have h2 : (0 : ℝ) < c' := c'.2
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul' h1.le, ← ENNReal.ofReal_mul h2.le, ← hκ]
  congr 2; field_simp

/-- **One level.** `c, c'` are the inverse units of `F, G`, `κ = c/c'` is the ratio of the units. -/
theorem lev_of {Λ H τ ρ κ : ℝ} (hΛ : 0 < Λ) (hH : 0 < H) (hκ : (c : ℝ) / c' = κ) (hT : Tau (affMet c r z F) (affMet c' r z G) H τ H ρ) (hS : Start (affMet c r z F) (affMet c' r z G) H ρ)
    (hlow : ENNReal.ofReal Λ⁻¹ ≤ intSetDist (affMet c r z F) (shl 0 1) (lsph 0 1) (lsph 0 2)) : Lev F G z r (r * ρ) τ (H * (1 + Λ) * κ) := by
  have hc' : ENNReal.ofReal (c' : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 c'.2).ne'
  constructor
  · intro P a b A a' b' hP hA
    have h1 := hT _ a b _ a' b' (arm_back (c := c) hP) (arm_back (c := c') hA)
    have h2 := absorb hΛ hH (arm_ge hlow (arm_back (c := c) hP))
    have h3 := h1.trans (show _ ≤ ENNReal.ofReal τ * (affMet c' r z G).len ((affE r z).symm ∘ A) a' b' + ENNReal.ofReal (H * (1 + Λ)) * (affMet c r z F).len ((affE r z).symm ∘ P) a b by
      rw [add_right_comm, add_comm (ENNReal.ofReal τ * _)]; exact add_le_add_left h2 _)
    rw [intSetDist_aff, image_buf, image_nb, image_tr, image_tr, symm_comp, symm_comp, len_back, len_back, affE_zero, mul_one, unit_eq hκ, mul_left_comm, ← mul_add, ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top] at h3
    exact h3
  · intro P a b hP
    have h3 := (hS _ a b (arm_back (c := c) hP)).trans (absorb hΛ hH (arm_ge hlow (arm_back (c := c) hP)))
    rw [intSetDist_aff, image_nb, image_tr, symm_comp, len_back, image_cbox, unit_eq hκ, ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top] at h3
    have h4 : affE r z '' bufS d ⊆ obox z (9 / 4 * r) := by
      rw [mul_comm (9 / 4 : ℝ), ← affE_zero (r := r) (z := z), ← image_obox (z := z), affE_zero]
      exact image_mono sdiff_subset
    have h5 : affE r z (halfPt d) = z + (r : ℝ) • halfPt d := rfl
    rw [h5, show (r : ℝ) * (1 / 8) = r / 8 by ring] at h3
    refine le_trans ?_ h3
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => by
      have := LQGMetric.MetricGeometry.internalEDist_anti (image_mono (f := G.pt) h4) (G.pt x) (G.pt y)
      exact this

end

/-- **The test `pkg ∧ tau` at `(z,2^{-j})`** gives the hypotheses of J2 there, in both directions. -/
theorem lev_of_test {Λ H τ ψ q v : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hΛ : 0 < Λ) (hH : 0 < H) {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} (h : ((Tst.pkg Λ).and (.tau H τ)).At ψ q a v D T z j) :
    Lev D T z (rad j) (rad j * gap ((v - j) / 2)) τ (H * (1 + Λ) * kap ψ q a v j) ∧ Lev T D z (rad j) (rad j * gap ((v - j) / 2)) τ (H * (1 + Λ) * (kap ψ q a v j)⁻¹) := by
  obtain ⟨c, h1, h2⟩ := h
  have h1 : PkgEv _ _ _ _ := h1
  have h2 : TauEv _ _ _ _ _ := h2
  have hk := uT_div_uD (ψ := ψ) (q := q) (v := v) (c := c) ha j
  have p1 : (0 : ℝ) < uT ψ a v j c := (uT ψ a v j c).2
  have p2 : (0 : ℝ) < uD ψ q j c := (uD ψ q j c).2
  refine ⟨lev_of hΛ hH ?_ h2.dt h2.sdt h1.half_D.cross_lower, lev_of hΛ hH ?_ h2.td h2.std h1.half_T.cross_lower⟩
  · rw [← hk, Positive.coe_inv, Positive.coe_inv]; field_simp
  · rw [← hk, Positive.coe_inv, Positive.coe_inv]; field_simp

end AlmostSureLFPP.Cmp
