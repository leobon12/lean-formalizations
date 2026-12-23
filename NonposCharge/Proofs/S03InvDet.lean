import NonposCharge.Defs.S03
import NonposCharge.Proofs.S06InsArm
import PositiveQMetric.S05.BadChains

/-!
# Deterministic part of Lemma 3.4 (`lem:invtail`)

A path from `x ∈ V` to `∂C_ϱ(x)` completes a crossing of a good shell, if no chain of bad vertices is long; hence a lower bound for the
escape distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- First exit of a path from `C°_ϱ(x)`. -/
theorem exists_exit_cube {Q : ℝ → Space d} {x : Space d} {ϱ : ℝ} (hϱ : 0 < ϱ) (hQ : ContinuousOn Q (Icc 0 1)) (h0 : Q 0 = x)
    (h1 : Q 1 ∉ obox x ϱ) : ∃ τ ∈ Icc (0 : ℝ) 1, 0 < τ ∧ Q τ ∈ lsph x ϱ ∧ MapsTo Q (Icc 0 τ) (cbox x ϱ) := by
  have hx : Q 0 ∈ obox x ϱ := by rw [h0]; intro i; simpa using hϱ
  obtain ⟨τ, hτ, hfr, hb⟩ := HigherDimLQGMetric.S6a.exists_first_exit (HigherDimLFPP.DGZ.isOpen_obox x ϱ) hQ hx ⟨zero_le_one, le_rfl⟩ h1
  have hcl : closure (obox x ϱ) ⊆ cbox x ϱ :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x ϱ) (HigherDimLFPP.DGZ.isClosed_cbox x ϱ)
  have hno : Q τ ∉ obox x ϱ := by
    have := hfr.2
    rwa [(HigherDimLFPP.DGZ.isOpen_obox x ϱ).interior_eq] at this
  refine ⟨τ, hτ, lt_of_le_of_ne hτ.1 fun h => hno (h ▸ hx), ⟨hcl hfr.1, hno⟩, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with h | h
  · rw [h]; exact hcl hfr.1
  · exact HigherDimLFPP.DGZ.obox_subset_cbox x ϱ (hb s ⟨hs.1, h⟩)

/-- The remark after Definition 3.2, for paths which leave `C°_ϱ(x)`. -/
theorem escape_le_of_exit {ξ : ℝ} {f : Space d → ℝ} {V : Set (Space d)} {ϱ : ℝ} (hϱ : 0 < ϱ) {Q : ℝ → Space d} {x y : Space d}
    (hQ : HigherDimLFPP.IsPcwC1Path Q x y) (hx : x ∈ V) (hy : y ∉ obox x ϱ) : escape ξ f V ϱ ≤ weightedLength ξ f Q := by
  obtain ⟨τ, hτ, hτ0, hs, -⟩ := exists_exit_cube hϱ hQ.continuousOn hQ.source (by rwa [hQ.target])
  have h := hQ.subPath le_rfl hτ0.le hτ.2
  rw [hQ.source] at h
  refine (escape_le_weightedLength h hx hs).trans ((weightedLength_subPath_le ξ f Q hτ0).trans ?_)
  exact lintegral_mono_set (Icc_subset_Icc_right hτ.2)

/-- `T ≥ Λ(C_1,1)`. -/
theorem escape_le_crossing (ξ : ℝ) (f : Space d → ℝ) : escape ξ f (cbox 0 1) 1 ≤ crossing ξ f := by
  refine le_iInf fun p => le_iInf fun Q => escape_le_of_exit one_pos Q.2.1 p.1.2.1 fun hy => ?_
  refine p.2.2.2 fun i => ?_
  have h1 := p.1.2.1 i
  have h2 := hy i
  have h3 := abs_sub_le ((p.2 : Space d) i) ((p.1 : Space d) i) ((0 : Space d) i)
  linarith

theorem lsph_zero_radius (hd : 0 < d) (x : Space d) : lsph x 0 = {x} := by
  ext y
  rw [mem_lsph_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    ext i
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (h i) (abs_nonneg _)))
  · rintro rfl
    exact ⟨fun i => by simp, ⟨0, hd⟩, by simp⟩

/-- `Λ_f(V,ϱ) ≥ ϱ e^{ξ m}` if `f ≥ m` near `V`. -/
theorem le_escape_of_le (hd : 0 < d) {ξ : ℝ} (hξ : 0 ≤ ξ) {f : Space d → ℝ} (hf : Continuous f) {V : Set (Space d)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    {m : ℝ} (hm : ∀ x ∈ V, ∀ y ∈ cbox x ϱ, m ≤ f y) : ENNReal.ofReal (ϱ * Real.exp (ξ * m)) ≤ escape ξ f V ϱ := by
  refine le_iInf₂ fun x hx => ?_
  rw [← lsph_zero_radius hd x, weightedSetDistanceIn_eq_ofReal ξ hf ⟨_, add_smul_e₁_mem_lsph hd x le_rfl⟩
    ⟨_, add_smul_e₁_mem_lsph hd x hϱ.le⟩ fun x _ y _ => pcwJoined_univ x y]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := exp_mul_le_acrossDist (ξ := ξ) hd hf (c := x) le_rfl hϱ fun z hz => mul_le_mul_of_nonneg_left (hm x hx z hz.1) hξ
  rw [sub_zero, mul_comm] at h
  exact h

/-- Steps 2 and 3 of the proof, for one outcome: `f = G + F`, `s = 2^{-m}`. -/
theorem le_escape_of_no_chain {ξ : ℝ} (hξ : 0 ≤ ξ) {f G F : Space d → ℝ} (hF : Continuous F) (hsplit : ∀ x, f x = G x + F x)
    {V : Set (Space d)} {ϱ : ℝ} (hϱ : 0 < ϱ) {m N L : ℕ} {s : ℝ} (hs : s = (2 : ℝ) ^ (-(m : ℝ)))
    (hV : ∀ x ∈ V, cbox x ϱ ⊆ obox (latPt s (0 : Zd d)) (s * N)) (hN : 1 ≤ N) (bad : Zd d → Prop) {c m₀ : ℝ}
    (hgood : ∀ z, ¬ bad z → ENNReal.ofReal c ≤ shellCross ξ F m (latPt s z))
    (hG : ∀ x ∈ obox (latPt s (0 : Zd d)) (s * N), m₀ ≤ G x)
    (hsmall₁ : ((L : ℝ) + 2) * s < ϱ / 3) (hsmall₂ : (2 * 1 + 1) * s < 2 * ϱ / 3)
    (hno : ¬ ∃ x ∈ boxF (0 : Zd d) N, ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
        (∀ y ∈ γ, bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x) :
    ENNReal.ofReal (c * Real.exp (ξ * m₀)) ≤ escape ξ f V ϱ := by
  have hs0 : 0 < s := hs ▸ Real.rpow_pos_of_pos two_pos _
  have hs2 : (2 : ℝ) ^ (1 - (m : ℝ)) = 2 * s := by rw [hs, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  refine le_iInf₂ fun x hx => le_iInf fun p => le_iInf fun Q => ?_
  have hp1 : (p.1 : Space d) = x := p.1.2
  have hQ := Q.2.1
  obtain ⟨τ, hτ, hτ0, hτs, hmap⟩ := exists_exit_cube hϱ hQ.continuousOn (hQ.source.trans hp1) (by rw [hQ.target]; exact p.2.2.2)
  have hbox : MapsTo Q.1 (Icc 0 τ) (obox (latPt s (0 : Zd d)) (s * N)) := hmap.mono_right (hV x hx)
  obtain ⟨z, u, v, hz, hu, huv, hv, h1, h2, h3⟩ := macroscopic_good_wide_shell (R := 1) hs0 le_rfl hϱ hτ0.le
    (hQ.continuousOn.mono (Icc_subset_Icc_right hτ.2)) hbox hN bad
    (by obtain ⟨-, i, hi⟩ := mem_lsph_iff.1 hτs
        have e := hQ.source.trans hp1
        exact ⟨i, by rw [e]; exact hi.ge⟩) hsmall₁ hsmall₂ hno
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [one_mul, mul_one] at h3
  have harm := setDistance_le_arm ξ hF hQ hu (hv.trans hτ.2) (z := latPt s z) (r₁ := s) (r₂ := 2 * s) ⟨huv, h3, Or.inl ⟨h1, h2⟩⟩
  have hg := hgood z hz
  rw [shellCross, hs2, ← hs] at hg
  calc ENNReal.ofReal (c * Real.exp (ξ * m₀)) = ENNReal.ofReal (Real.exp (ξ * m₀)) * ENNReal.ofReal c := by
        rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (Real.exp (ξ * m₀)) * ∫⁻ r in Icc u v, lenDensity ξ F Q.1 r := by gcongr; exact hg.trans harm
    _ = ∫⁻ r in Icc u v, ENNReal.ofReal (Real.exp (ξ * m₀)) * lenDensity ξ F Q.1 r := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ r in Icc u v, lenDensity ξ f Q.1 r := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        rw [lenDensity, lenDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, hsplit]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left (hG _ (hbox ⟨hu.trans hr.1, hr.2.trans hv⟩)) hξ
        linarith
    _ ≤ weightedLength ξ f Q.1 := lintegral_mono_set (Icc_subset_Icc hu (hv.trans hτ.2))

/-- A long chain of bad sites lies in a large bad component. -/
theorem mem_largeBad_of_chain {Ω : Type*} {B : Zd d → Set Ω} {ω : Ω} {A : Finset (Zd d)} {L : ℕ}
    (h : ∃ x ∈ A, ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧ (∀ y ∈ γ, ω ∈ B y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x) :
    ω ∈ largeBadKComponent 1 B A L := by
  obtain ⟨x, hx, γ, hhd, hch, hbad, y, hy, hyx⟩ := h
  have key : ∀ (γ : List (Zd d)) (x : Zd d), γ.head? = some x → γ.IsChain SAdj → (∀ y ∈ γ, ω ∈ B y) → ∀ y ∈ γ,
      Relation.ReflTransGen (StepIn {w | ω ∈ B w} (KAdj 1)) x y := by
    intro γ
    induction γ with
    | nil => simp
    | cons a l ih =>
      intro x hhd hch hbad y hy
      obtain rfl : a = x := by simpa using hhd
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .refl
      · cases l with
        | nil => simp at hy
        | cons b l =>
          rw [List.isChain_cons_cons] at hch
          exact .head ⟨hbad _ (by simp), hbad _ (by simp), kAdj_one.2 hch.1⟩
            (ih b rfl hch.2 (fun y hy => hbad y (List.mem_cons_of_mem _ hy)) y hy)
  refine ⟨x, hx, hbad x (List.mem_of_head? hhd), y, x, key γ x hhd hch hbad y hy, .refl, ?_⟩
  simp only [WithinInf, not_forall, not_le] at hyx
  obtain ⟨i, hi⟩ := hyx
  exact ⟨i, by exact_mod_cast hi.le⟩

end NonposCharge.Proofs
