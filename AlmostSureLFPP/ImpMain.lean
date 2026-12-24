import AlmostSureLFPP.ImpBracket
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Step J3, part 2: the greedy choice and the theorem

`local_`: a root near `P(t)` gives a crossing and the interval of the visits. `main`: finite cover of the compact trace, then disjoint cubes
`Q_{4r_k}(z_k)` chosen by size; the cubes `Q_{20r_k}(z_k)` cover the trace, so the intervals of `bracket` cover `[α,β]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Imp
variable {d : ℕ} {F : ExtMetric (Space d)} {S : Set (Space d)} {P : ℝ → Space d} {L : ℝ}

/-- if `z` is close to `y` and `y` far from `x`, then `x` is far from `z` -/
theorem far {x y z : Space d} {ρ δ ρ' : ℝ} (h : y ∉ obox x ρ) (hz : z ∈ cbox y δ) (hρ : ρ' + δ ≤ ρ) : x ∉ obox z ρ' := fun h' => h fun i => by
  have h1 := h' i
  have h2 := hz i
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h2
  constructor <;> linarith

theorem local_ (hE : EucCont F) (hG : IsGeod F S P 0 L) (hp : LenPar F P L) {m H τ A₁ r₁ r s : ℝ} {z : Space d} (hH : 0 < H) (hτ : 0 ≤ τ) (hA : 0 ≤ A₁)
    (hτA : 4 * τ * A₁ ≤ 1) (hr : 0 < r) (hr₁ : r ≤ r₁) (hS : nb (200 * r₁) (tr P 0 L) ⊆ S) {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ L) (hαβ : P β ∉ cbox (P α) (10 * r₁))
    {t : ℝ} (ht : t ∈ Icc α β) (h0 : P t ∉ obox (P 0) (200 * r₁)) (hL : P t ∉ obox (P L) (200 * r₁)) (hR : Root F P L m H τ A₁ z r s) (hz : z ∈ cbox (P t) (r / 20)) :
    ∃ a b σ σ', α ≤ a ∧ a ≤ b ∧ b ≤ β ∧ b - a ≤ 2 * H * s ∧ m * s ≤ b - a ∧ (IsArm F z r P a b ∨ IsArm F z r (fun u => P (a + b - u)) a b) ∧
      {t ∈ Icc 0 L | P t ∈ cbox z (20 * r)} ⊆ Icc σ σ' ∧ σ' - σ ≤ 2 * H * s := by
  have htL : t ∈ Icc 0 L := ⟨hα.trans ht.1, ht.2.trans hβ⟩
  have hzt : P t ∈ cbox z (r / 20) := fun i => by rw [abs_sub_comm]; exact hz i
  have hbuf : buf z (32 * r) ⊆ S := fun x hx => hS ⟨P t, mem_image_of_mem P htL, fun i => by
    have h1 := hx.1 i
    have h2 := hz i
    rw [abs_lt] at h1
    rw [abs_le] at h2 ⊢
    constructor <;> linarith⟩
  obtain ⟨σ, σ', hσ, hσ'⟩ := bracket hE hG hp hH hτ hA hτA hr hR hbuf (far h0 hz (by linarith)) (far hL hz (by linarith)) htL (cbox_mono z (by linarith) hzt)
  have hend : P α ∉ obox z (2 * r) ∨ P β ∉ obox z (2 * r) := by
    by_contra h
    push Not at h
    refine hαβ fun i => ?_
    have h1 := h.1 i
    have h2 := h.2 i
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := crossing hE hG hp (z := z) hr hα hβ ⟨t, ht, cbox_mono z (by linarith) hzt⟩
    (hend.elim (fun h => ⟨α, ⟨le_rfl, ht.1.trans ht.2⟩, h⟩) (fun h => ⟨β, ⟨ht.1.trans ht.2, le_rfl⟩, h⟩))
  have hin : ∀ u ∈ Icc a b, u ∈ Icc σ σ' := fun u hu => hσ ⟨⟨hα.trans (h1.trans hu.1), hu.2.trans (h3.trans hβ)⟩, cbox_mono z (by linarith) (h4 hu).1⟩
  have ha := hin a ⟨le_rfl, h2⟩
  have hb := hin b ⟨h2, le_rfl⟩
  have hl := hp a b (hα.trans h1) h2 (h3.trans hβ)
  refine ⟨a, b, σ, σ', h1, h2, h3, by linarith [ha.1, hb.2], ?_, h5, hσ, hσ'⟩
  refine (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 ?_
  rcases h5 with h | h
  · exact (hR.lower _ a b h).trans_eq hl
  · exact (hR.lower _ a b h).trans_eq ((F.len_reverse P h2).trans hl)

/-- **J3 (improvable fraction).** -/
theorem main (d : ℕ) : Skel.StJ3 d := by
  intro _ F hE S P L _ hG hp m H τ A₁ r₁ Rad hm hH hτ hA hτA hRad hS α β hα hαβ hβ hne hfar U hU hroot
  have hcP : ContinuousOn P (Icc 0 L) := hE P 0 L hG.curve hG.finite
  choose! z r hrR s hUs hz using hroot
  have hex := fun t (ht : t ∈ Icc α β) => local_ hE hG hp hH hτ hA hτA (hRad _ (hrR t ht)).1 (hRad _ (hrR t ht)).2 hS hα hβ hne ht (hfar t ht).1 (hfar t ht).2 (hU _ _ _ (hUs t ht)) (hz t ht)
  choose! a b σ σ' h1 h2 h3 h4 h5 h6 h7 h8 using hex
  have hr0 : ∀ t ∈ Icc α β, 0 < r t := fun t ht => (hRad _ (hrR t ht)).1
  -- a finite cover of the trace
  have hK : IsCompact (tr P α β) := isCompact_Icc.image_of_continuousOn (hcP.mono (Icc_subset_Icc hα hβ))
  obtain ⟨T, hT, hTf, hTc⟩ := hK.elim_finite_subcover_image (b := Icc α β) (c := fun t => obox (z t) (r t / 10)) (fun t _ => HigherDimLFPP.DGZ.isOpen_obox _ _) (by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_iUnion₂.2 ⟨t, ht, fun i => ?_⟩
    rw [abs_sub_comm]
    exact (hz t ht i).trans_lt (by linarith [hr0 t ht]))
  -- disjoint cubes, chosen by size
  obtain ⟨u, huT, hud, huc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement (fun t => cbox (z t) (4 * r t)) T r 2 one_lt_two (fun t ht => (hr0 t (hT ht)).le) r₁
    (fun t ht => (hRad _ (hrR t (hT ht))).2) (fun t ht => ⟨z t, fun i => by have := hr0 t (hT ht); simp only [sub_self, abs_zero]; linarith⟩)
  have huI : ∀ t ∈ u, t ∈ Icc α β := fun t ht => hT (huT ht)
  have huf : u.Finite := hTf.subset huT
  have hcov : Icc α β ⊆ ⋃ k ∈ huf.toFinset, Icc (σ k) (σ' k) := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (hTc (mem_image_of_mem P ht))
    obtain ⟨k, hk, ⟨x, hx1, hx2⟩, hik⟩ := huc i hi
    refine mem_iUnion₂.2 ⟨k, huf.mem_toFinset.2 hk, h7 k (huI k hk) ⟨⟨hα.trans ht.1, ht.2.trans hβ⟩, fun j => ?_⟩⟩
    have e1 := hti j
    have e2 := hx1 j
    have e3 := hx2 j
    have e4 := hr0 k (huI k hk)
    rw [abs_lt] at e1
    rw [abs_le] at e2 e3 ⊢
    constructor <;> linarith
  have hlen : ∀ k ∈ huf.toFinset, σ' k - σ k ≤ 2 * H / m * (b k - a k) := fun k hk => by
    have hk' := huI k (huf.mem_toFinset.1 hk)
    refine (h8 k hk').trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    have := mul_le_mul_of_nonneg_left (h5 k hk') (by positivity : 0 ≤ 2 * H)
    linarith
  have hnn : ∀ k ∈ huf.toFinset, 0 ≤ 2 * H / m * (b k - a k) := fun k hk => mul_nonneg (by positivity) (by linarith [h2 k (huI k (huf.mem_toFinset.1 hk))])
  have hsum : β - α ≤ ∑ k ∈ huf.toFinset, 2 * H / m * (b k - a k) := by
    refine (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hnn)).1 ?_
    rw [← Real.volume_Icc, ENNReal.ofReal_sum_of_nonneg hnn]
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (hlen k hk)
  rw [← Finset.mul_sum] at hsum
  let e := huf.toFinset.equivFin.symm
  have hmem : ∀ k, (e k : ℝ) ∈ u := fun k => huf.mem_toFinset.1 (e k).2
  refine ⟨huf.toFinset.card, fun k => z (e k), fun k => r (e k), fun k => s (e k), fun k => a (e k), fun k => b (e k), fun k => ?_, fun i k hik => ?_, ?_⟩
  · have hk := huI _ (hmem k)
    exact ⟨hrR _ hk, hUs _ hk, h1 _ hk, h2 _ hk, h3 _ hk, h4 _ hk, h6 _ hk⟩
  · exact hud (hmem i) (hmem k) fun h => hik (e.injective (Subtype.ext h))
  · have h9 : ∑ k, (b (e k) - a (e k)) = ∑ k ∈ huf.toFinset, (b k - a k) := by
      rw [e.sum_comp (fun k : huf.toFinset => b k - a k), Finset.sum_coe_sort huf.toFinset (fun k => b k - a k)]
    rw [h9, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm] at hsum
    linarith

end AlmostSureLFPP.Imp
