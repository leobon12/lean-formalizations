import AllChargeCovariance.CerCertC

/-!
# The certificate for `q > 0`, part 4d: the certificate (`meshCert`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open Sta

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem Ctx.certified {P₀ : Polynomial ℝ} {T C₁ c : ℝ} {Λ : ℕ} {η : ℕ → Space d → ℝ} {E : ExtMetric (Space d)} {v : ℕ → Space d → Zd d} (h : Ctx K ξ P₀ T C₁ Λ η E v)
    (hc : 0 < c) (hlow : LowAt ξ (charge K ξ) c Λ η E) (h1 : C₁ ≤ Λ) (h2 : c ≤ Λ) (h3 : 3 ≤ Λ) (h4 : 7 * d + 2 + ξ * C₁ / Real.log 2 + |ξ * charge K ξ| ≤ Λ) :
    Certified ξ (charge K ξ) Λ ⊤ η E E := by
  have hL3 : (3 : ℝ≥0∞) ≤ Λ := by exact_mod_cast h3
  have hL2 : (2 : ℝ≥0∞) ≤ Λ := le_trans (by norm_num) hL3
  have hA : (annA : Set (Space d)) ⊆ cbox 0 16 := annA_sub le_rfl
  have hhor : ∀ l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((7 * d + 2 + ξ * C₁ / Real.log 2 + |ξ * charge K ξ|) * (l : ℝ))) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((Λ : ℝ) * l)) := fun l =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right h4 l.cast_nonneg))
  have hs0 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have hsub : ∀ l : ℕ, Λ ≤ l → ∀ S : Set (Space d), ∀ z ∈ S, cbox z (radP P₀ l) ⊆ supNhd S ((2 : ℝ) ^ (-(l : ℝ) / 2)) := fun l hl S z hz w hw =>
    ⟨z, hz, cbox_sub_cbox (by linarith [h.rad_le l hl, h.rad_pos l]) hw⟩
  refine ⟨h.one_le, fun i hi x hx => ?_, fun l hl _ X' hX' x hx y hy hxy => ?_, fun l hl _ S _ hS hSA x hx y hy => ?_, fun l j hl hlj _ r w hr hrA x hx y hy => ?_,
    fun l hl _ S _ hS hSA x hx y hy => ?_⟩
  · exact (h.mesh.sup i hi x (cbox_sub_cbox (by norm_num) (hA hx))).trans (mul_le_mul_of_nonneg_right h1 i.cast_nonneg)
  · have hX : X' = E := by rcases hX' with h | h <;> exact h
    rw [hX]
    refine (le_trans (ENNReal.ofReal_le_ofReal ?_) (hlow l hl x (hA hx) y hxy)).trans (Sav.le_intDist E annA x y)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc h2) (uFun_pos_all _ _ _ _ _).le
  · have hS16 : S ⊆ cbox 0 16 := (sub_supNhd (hs0 _).le).trans (hSA.trans hA)
    have a1 := (Bind.intDist_anti E (hsub l hl S x hx) _ _).trans (h.to_point hl (hS16 hx))
    have a2 := (Bind.intDist_anti E (hsub l hl S y hy) _ _).trans (h.to_point hl (hS16 hy))
    have a3 := (h.horizontal hl hS.isPreconnected hS16 (hsub l hl S) hx hy).trans (hhor l)
    rw [Bind.intDist_comm] at a1
    refine (Bind.intDist_triangle E _ _ (spt v l x) _).trans ((add_le_add a1 ((Bind.intDist_triangle E _ _ (spt v l y) _).trans (add_le_add a3 a2))).trans ?_)
    rw [add_left_comm, mul_add]
    exact add_le_add le_rfl (add_le_add (mul_le_mul' hL2 le_rfl) (mul_le_mul' hL2 le_rfl))
  · have hj : Λ ≤ j := hl.trans hlj
    have hjr : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ r := le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : (l : ℝ) ≤ j := by exact_mod_cast hlj
      linarith)) hr
    have hr16 : cbox w r ⊆ cbox (0 : Space d) 16 := (cbox_sub_cbox (by linarith [hs0 (-(l : ℝ) / 2)])).trans (hrA.trans hA)
    obtain ⟨b1, b2⟩ := h.to_pull hj hjr hx (hr16 hx)
    obtain ⟨b3, b4⟩ := h.to_pull hj hjr hy (hr16 hy)
    refine ⟨_, b1, _, b3, b2.trans (mul_le_mul' hL3 le_rfl), b4.trans (mul_le_mul' hL3 le_rfl), ?_⟩
    have c1 := h.in_cube hl hlj hr hx (hr16 hx)
    have c2 := h.in_cube hl hlj hr hy (hr16 hy)
    rw [Bind.intDist_comm] at c1
    have g1 := h.rad_le l hl
    have g2 := h.rad_pos l
    have hr0 : 0 < r := (hs0 _).trans_le hr
    have hsm : (2 : ℝ) ^ (5 - (j : ℝ)) ≤ radP P₀ l := by
      have h5 : (2 : ℝ) ^ (5 - (j : ℝ)) = 32 * (2 : ℝ) ^ (-(j : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num
      have h6 : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(l : ℝ)) := scale_le (by exact_mod_cast hlj)
      have := h.rad_ge l; have := hs0 (-(l : ℝ))
      rw [h5]; linarith
    have c3 := (h.horizontal hl (A := cbox w (r - 2 * radP P₀ l)) (V := cbox w (r - (2 : ℝ) ^ (5 - (j : ℝ)))) (PositiveQMetric.convex_cbox' _ _).isPreconnected
      ((cbox_sub_cbox (by linarith)).trans hr16) (fun z hz p hp => cbox_sub_cbox (by linarith) (mem_cbox_trans hp hz))
      (pull_mem (s := 2 * radP P₀ l) hr0 (by positivity) (by linarith) hx).1 (pull_mem (s := 2 * radP P₀ l) hr0 (by positivity) (by linarith) hy).1).trans (hhor l)
    refine (Bind.intDist_triangle E _ _ _ _).trans ((add_le_add c1 ((Bind.intDist_triangle E _ _ _ _).trans (add_le_add c3 c2))).trans ?_)
    rw [add_left_comm, mul_add]
    exact add_le_add le_rfl (add_le_add (mul_le_mul' hL3 le_rfl) (mul_le_mul' hL3 le_rfl))
  · have hS16 : S ⊆ cbox 0 16 := (sub_supNhd (hs0 _).le).trans (hSA.trans hA)
    have hr : radP P₀ l ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) := by linarith [h.rad_le l hl, h.rad_pos l]
    refine (iInf₂_le_of_le (spt v l x) (cbox_sub_cbox hr (h.spt_mem' hl x)) (iInf₂_le (spt v l y) (cbox_sub_cbox hr (h.spt_mem' hl y)))).trans ?_
    exact (h.horizontal hl hS.isPreconnected hS16 (hsub l hl S) hx hy).trans (hhor l)

/-- **Part 4.** -/
theorem meshCert (hξ : 0 < ξ) : MeshCert K ξ := by
  intro P₀ hP₀ T C₁ c hT hC₁ hc M
  obtain ⟨m₁, h₁⟩ := Apx.exists_poly_small P₀
  obtain ⟨m₂, h₂⟩ := Con.exists_rad_succ_le hP₀.coeff_nonneg
  obtain ⟨m₃, h₃⟩ := Sha.exists_poly_le ((12 * P₀ + 1) * P₀ * Polynomial.C T) (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num : (0 : ℝ) < 1 / 8)
  set c₂ : ℝ := 7 * d + 2 + ξ * C₁ / Real.log 2 + |ξ * charge K ξ| with hc₂
  set Λ : ℕ := max 3 (max M (max m₁ (max m₂ (max m₃ (max ⌈C₁⌉₊ (max ⌈c⌉₊ ⌈c₂⌉₊)))))) with hΛ
  have a : 3 ≤ Λ ∧ M ≤ Λ ∧ m₁ ≤ Λ ∧ m₂ ≤ Λ ∧ m₃ ≤ Λ ∧ ⌈C₁⌉₊ ≤ Λ ∧ ⌈c⌉₊ ≤ Λ ∧ ⌈c₂⌉₊ ≤ Λ := by omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  refine ⟨Λ, fun η E hη hE hmesh hlow => ?_⟩
  have hR : ∀ k : ℕ, Λ ≤ k → (meshLab ξ (kapX K ξ) η E T (k + 1)).eventR k := fun k hk => hmesh.clusters k (a2.trans hk)
  have hv : ∀ (i : ℕ) (x : Space d), ∃ w, Λ ≤ i → (meshLab ξ (kapX K ξ) η E T (i + 1)).IsNear i x w := fun i x => by
    by_cases hi : Λ ≤ i
    · obtain ⟨w, hw⟩ := (hP₀.component (meshLab ξ (kapX K ξ) η E T (i + 1)) i (HigherDimLQGMetric.DGZ.isBounded_obox _ _) (Nat.le_succ i) (hR i hi)).2 x
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose v hv using hv
  have hctx : Ctx K ξ P₀ T C₁ Λ η E v := {
    hξ := hξ, poly := hP₀, hT := hT, one_le := by omega, cont := hη, reg := hE
    mesh := ⟨hR, fun k hk => hmesh.osc k (a2.trans hk), fun k hk => hmesh.sup k (a2.trans hk)⟩
    near := fun i hi x => hv i x hi
    rad_le := fun i hi => by have := h₁ i (a3.trans hi); unfold radP; rw [← mul_assoc]; exact this
    rad_succ := fun i hi => h₂ i (a4.trans hi)
    bud := fun i hi => by have := h₃ i (a5.trans hi); simpa using this }
  exact hctx.certified hc (fun l hl => hlow l (a2.trans hl)) ((Nat.le_ceil _).trans (by exact_mod_cast a6)) ((Nat.le_ceil _).trans (by exact_mod_cast a7)) a1
    ((Nat.le_ceil c₂).trans (Nat.cast_le.2 a8))

end AllChargeCovariance.Cer
