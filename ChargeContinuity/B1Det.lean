import StrongConfluence.CrsDet

/-!
# `StB1`, part 2: the deterministic half

* `exists_far`: a set of diameter `≥ ρ` has two points with a coordinate which differs by `ρ/(2d)`.
* **`le_len`**: `E` locally regular, `w ≥ l` on `V`. If every site off `B` has shell cost `≥ β` in `E`, and `B` has no `∗`-chain of diameter `≥ L` near the cube of radius `N`, then every path in `V` whose ends (or two of whose points)
  differ by `δ` in one coordinate has `w·E`-length at least `lβ`. This is `Crs.le_len_of_no_large` for paths which need not cross a shell.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry Relation
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open StrongConfluence StrongConfluence.Tkt
open scoped ENNReal

namespace ChargeContinuity.B1
variable {d : ℕ}

theorem norm_le_of_coord (hd : 0 < d) {x : Space d} {δ : ℝ} (h : ∀ i, |x i| ≤ δ) : ‖x‖ ≤ d * δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (h ⟨0, hd⟩)
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = d * δ ^ 2 := by simp
    _ ≤ (d * δ) ^ 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sq_nonneg δ)]

theorem exists_far (hd : 0 < d) {Q : ℝ → Space d} {I : Set ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ Metric.diam (Q '' I)) : ∃ s ∈ I, ∃ t ∈ I, ∃ i, ρ / (2 * d) ≤ |Q s i - Q t i| := by
  by_contra hc
  push Not at hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Metric.diam (Q '' I) ≤ ρ / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    refine (norm_le_of_coord hd (δ := ρ / (2 * d)) fun i => (hc s hs t ht i).le).trans (le_of_eq ?_)
    field_simp
  linarith

theorem le_len {E : ExtMetric (Space d)} (hE : Reg E) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {V : Set (Space d)} {B : Set (Zd d)} {β r δ l L N : ℝ} (hr : 0 < r) (hrδ : 5 * r ≤ δ)
    (hL : L * r ≤ δ - r) (hV : ∀ x ∈ V, ∀ i, |x i| ≤ N) (hl : ∀ x ∈ V, l ≤ w x) (hB : ∀ z, z ∉ B → ENNReal.ofReal β ≤ shCross E (latPt r z) r 1 2)
    (hno : ∀ u v, u ∈ B → (∀ i, |latPt r u i| ≤ N + r) → ReflTransGen (StepIn B SAdj) u v → ∀ i, |(u i : ℝ) - (v i : ℝ)| < L)
    {Q : ℝ → Space d} {v v' : ℝ} (hQ : (weylMet E w).IsCurve Q v v') (hf : (weylMet E w).len Q v v' ≠ ∞) (hQV : MapsTo Q (Icc v v') V)
    {s t : ℝ} (hs : s ∈ Icc v v') (ht : t ∈ Icc v v') {i : Fin d} (hi : δ ≤ |Q s i - Q t i|) : ENNReal.ofReal l * ENNReal.ofReal β ≤ (weylMet E w).len Q v v' := by
  wlog hst : s ≤ t generalizing s t
  · exact this ht hs (by rwa [abs_sub_comm]) (le_of_not_ge hst)
  obtain ⟨hQE, hfE⟩ := (weylMet_curve hE hw hpos).1 ⟨hQ, hf⟩
  have hcont : ContinuousOn Q (Icc v v') := isCurve_continuousOn hE hQE
  -- a crossing of a good shell is long enough
  have key : ∀ {z : Zd d}, z ∉ B → ∀ {s' t' : ℝ}, v ≤ s' → t' ≤ v' → ENNReal.ofReal β ≤ E.len Q s' t' → E.IsCurve Q s' t' → E.len Q s' t' ≠ ∞ → ENNReal.ofReal l * ENNReal.ofReal β ≤ (weylMet E w).len Q v v' := by
    intro z _ s' t' hs' ht' hβ hc hfin
    have hsub : Icc s' t' ⊆ Icc v v' := Icc_subset_Icc hs' ht'
    obtain ⟨Λ, hΛ⟩ := (isCompact_Icc.image_of_continuousOn (hw.comp_continuousOn (hcont.mono hsub))).bddAbove
    have h1 := (len_weylMet_bounds hE hw hpos hc hfin (fun x hx => hl _ (hQV (hsub hx))) fun x hx => hΛ (mem_image_of_mem _ hx)).1
    exact ((mul_le_mul_right hβ _).trans h1).trans (eVariationOn.mono _ hsub)
  by_contra hlt
  have hbad : ∀ τ ∈ Icc s t, Crs.site r (Q τ) ∈ B := fun τ hτ => by
    by_contra hgood
    have hβ := hB _ hgood
    have hτ' : τ ∈ Icc v v' := ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
    have hin : Q τ ∈ cbox (latPt r (Crs.site r (Q τ))) (r * 1) := fun j => by have := Crs.abs_site hr (Q τ) j; linarith
    have out : ∀ {x : ℝ}, δ / 2 ≤ |Q x i - Q τ i| → Q x ∉ obox (latPt r (Crs.site r (Q τ))) (r * 2) := fun {x} hx h => by
      have h1 := h i; have h2 := Crs.abs_site hr (Q τ) i
      have h3 := abs_sub_le (Q x i) (latPt r (Crs.site r (Q τ)) i) (Q τ i)
      rw [abs_sub_comm (latPt r (Crs.site r (Q τ)) i)] at h3
      linarith
    have h4 := abs_sub_le (Q s i) (Q τ i) (Q t i)
    rcases le_or_gt (δ / 2) |Q s i - Q τ i| with h5 | h5
    · have hsub : Icc v τ ⊆ Icc v v' := Icc_subset_Icc le_rfl hτ'.2
      have hsub' : Icc s τ ⊆ Icc v v' := Icc_subset_Icc hs.1 hτ'.2
      obtain ⟨s', t', hs', hst', ht', hc⟩ := exists_shCrossing' (z := latPt r (Crs.site r (Q τ))) hE ⟨hτ.1, hQE.2.mono hsub'⟩ (ne_top_of_le_ne_top hfE (eVariationOn.mono _ hsub')) hr one_pos one_lt_two (out h5) hin
      exact hlt (key hgood (hs.1.trans hs') (ht'.trans hτ'.2) (hβ.trans ((intSetDist_comm _ _).le.trans hc.cross_le)) hc.curve hc.finite)
    · have h6 : δ / 2 ≤ |Q t i - Q τ i| := by rw [abs_sub_comm (Q t i)]; linarith
      have hsub' : Icc τ t ⊆ Icc v v' := Icc_subset_Icc hτ'.1 ht.2
      obtain ⟨s', t', hs', hst', ht', hc⟩ := exists_shCrossing (z := latPt r (Crs.site r (Q τ))) hE ⟨hτ.2, hQE.2.mono hsub'⟩ (ne_top_of_le_ne_top hfE (eVariationOn.mono _ hsub')) hr one_pos one_lt_two hin (out h6)
      exact hlt (key hgood (hτ'.1.trans hs') (ht'.trans ht.2) (hβ.trans hc.cross_le) hc.curve hc.finite)
  have hchain := Crs.chain_of_path hst (hcont.mono (Icc_subset_Icc hs.1 ht.2)) hbad
  have hs1 := abs_le.1 (Crs.abs_site hr (Q s) i); have ht1 := abs_le.1 (Crs.abs_site hr (Q t) i)
  have h0 := hno _ _ (hbad s (left_mem_Icc.2 hst)) (fun j => by
    have h1 := abs_le.1 (hV _ (hQV hs) j)
    have h2 := abs_le.1 (Crs.abs_site hr (Q s) j)
    rw [abs_le]; constructor <;> linarith) hchain i
  have e : ∀ x : Space d, latPt r (Crs.site r x) i = r * (Crs.site r x i : ℝ) := fun _ => rfl
  rw [e] at hs1 ht1
  have h2 : |r * (Crs.site r (Q s) i : ℝ) - r * (Crs.site r (Q t) i : ℝ)| < L * r := by
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm]; exact mul_lt_mul_of_pos_right h0 hr
  have h3 := abs_lt.1 h2
  rcases le_abs.1 hi with h | h <;> linarith

end ChargeContinuity.B1
