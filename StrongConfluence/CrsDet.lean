import StrongConfluence.TktShell
import StrongConfluence.TktWeight
import PositiveQMetric.S03.ClusterTail
import NonposCharge.Defs.S05

/-!
# The lower bound for crossings, part 1: the deterministic half

* `chain_of_path`: the cells visited by a curve form a `∗`-chain.
* **`le_len_of_no_large`**: `E` (it will be `𝓛_r`), `w ≥ l` on the cube of radius `N`. If the bad sites of level `r` (crossing cost of `rz + r·A(1,2)` in `E` below `b`) have no
  large `∗`-component which meets the cube, then every crossing of the shell `A(a, a+δ)` has `w·E`-length at least `l b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry Relation
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLFPP.Perc
open StrongConfluence.Tkt
open scoped ENNReal

namespace StrongConfluence.Crs
variable {d : ℕ}

/-- the cell of size `r` of the point `x` -/
def site (r : ℝ) (x : Space d) : Zd d := fun i => round (x i / r)

theorem abs_site {r : ℝ} (hr : 0 < r) (x : Space d) (i : Fin d) : |x i - latPt r (site r x) i| ≤ r / 2 := by
  have h := abs_sub_round (x i / r)
  have e : x i - latPt r (site r x) i = r * (x i / r - (round (x i / r) : ℤ)) := by
    change x i - r * ((round (x i / r) : ℤ) : ℝ) = _
    rw [mul_sub, mul_div_cancel₀ _ hr.ne']
  rw [e, abs_mul, abs_of_pos hr]
  nlinarith

theorem site_step {r : ℝ} {x y : Space d} (h : ∀ i, |x i / r - y i / r| < 1) (hne : site r x ≠ site r y) : SAdj (site r x) (site r y) := by
  refine ⟨hne, fun i => ?_⟩
  have h1 := abs_le.1 (abs_sub_round (x i / r)); have h2 := abs_le.1 (abs_sub_round (y i / r)); have h3 := abs_lt.1 (h i)
  have h4 : |((round (x i / r) : ℤ) : ℝ) - (round (y i / r) : ℤ)| < 2 := by rw [abs_lt]; constructor <;> linarith
  have h5 : |round (x i / r) - round (y i / r)| < (2 : ℤ) := by exact_mod_cast h4
  exact Int.lt_add_one_iff.1 h5

/-- the visited cells, if they are all in `B`, are joined by a `∗`-chain in `B` -/
theorem chain_of_path {r : ℝ} {P : ℝ → Space d} {s t : ℝ} (hst : s ≤ t) (hP : ContinuousOn P (Icc s t)) {B : Set (Zd d)} (hB : ∀ τ ∈ Icc s t, site r (P τ) ∈ B) :
    ReflTransGen (StepIn B SAdj) (site r (P s)) (site r (P t)) := by
  refine (isPreconnected_Icc (a := s) (b := t)).induction₂' (fun x y => ReflTransGen (StepIn B SAdj) (site r (P x)) (site r (P y))) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => h1.trans h2)
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  have h1 : ∀ᶠ y in 𝓝[Icc s t] x, ∀ i, |P x i / r - P y i / r| < 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : ContinuousWithinAt (fun y => P x i / r - P y i / r) (Icc s t) x := by
      have h2 : ContinuousWithinAt (fun y => P y i) (Icc s t) x := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp_continuousWithinAt (hP x hx)
      exact continuousWithinAt_const.sub (h2.div_const r)
    have h3 := hc.abs.tendsto
    simp only [sub_self, abs_zero] at h3
    exact h3.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hys
  have step : ∀ {u v : Zd d}, u ∈ B → v ∈ B → (u ≠ v → SAdj u v) → ReflTransGen (StepIn B SAdj) u v := fun {u v} hu hv h => by
    by_cases huv : u = v
    · rw [huv]
    · exact .single ⟨hu, hv, h huv⟩
  exact ⟨step (hB x hx) (hB y hys) (site_step hy), step (hB y hys) (hB x hx) (site_step fun i => by rw [abs_sub_comm]; exact hy i)⟩

theorem le_len_of_no_large {E : ExtMetric (Space d)} (hE : Reg E) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {b r a δ l L N : ℝ} (hr : 0 < r) (ha : 0 < a) (hδ : 0 < δ) (haN : a + δ ≤ N)
    (hl : ∀ x ∈ cbox (0 : Space d) N, l ≤ w x) (hrδ : 5 / 2 * r ≤ δ / 3) (hL : L * r ≤ δ / 3 - r)
    (hno : ∀ u v, u ∈ {z | shCross E (latPt r z) r 1 2 < ENNReal.ofReal b} → (∀ i, |latPt r u i| ≤ N + r) →
      ReflTransGen (StepIn {z | shCross E (latPt r z) r 1 2 < ENNReal.ofReal b} SAdj) u v → ∀ i, |(u i : ℝ) - (v i : ℝ)| < L)
    {P : ℝ → Space d} {u v : ℝ} (hP : ShCrossing (weylMet E w) 0 1 a (a + δ) P u v) : ENNReal.ofReal l * ENNReal.ofReal b ≤ (weylMet E w).len P u v := by
  have hE' : Reg (weylMet E w) := hE.weyl hw hpos
  obtain ⟨hPE, hfE⟩ := (weylMet_curve hE hw hpos).1 ⟨hP.curve, hP.finite⟩
  have hcont : ContinuousOn P (Icc u v) := isCurve_continuousOn hE hPE
  have hPu := (Nrm.mem_lsph (by linarith)).1 hP.left
  have hPv := (Nrm.mem_lsph (by linarith)).1 hP.right
  rw [one_mul] at hPu hPv
  obtain ⟨s, t, hs, hst, ht, hfs, hft, hm⟩ := exists_level_piece (f := fun τ => supD 0 (P τ)) (p := a + δ / 3) (q := a + 2 * δ / 3) hPE.1 ((cont_supD 0).comp_continuousOn hcont)
    (by change supD 0 (P u) ≤ _; rw [hPu]; linarith) (by linarith) (by change _ ≤ supD 0 (P v); rw [hPv]; linarith)
  -- a coordinate with a large difference
  have far : ∀ {x y : Space d} {p q : ℝ}, 0 < p → 0 < q → supD 0 x ≤ p → supD 0 y = q → ∃ i, q - p ≤ |y i - x i| := fun {x y p q} hp hq hx hy => by
    have h1 : y ∉ obox (0 : Space d) q := fun h => by
      have := (supD_lt_iff hq).2 h; rw [hy] at this; exact lt_irrefl _ this
    have h2 : ∃ i, q ≤ |y i| := by
      by_contra hc; push Not at hc
      exact h1 fun i => by simpa using hc i
    obtain ⟨i, hi⟩ := h2
    have h3 : |x i| ≤ p := by simpa using (supD_le_iff hp.le).1 hx i
    exact ⟨i, by have := abs_sub_abs_le_abs_sub (y i) (x i); linarith⟩
  by_contra hlt
  rw [not_le] at hlt
  have hbad : ∀ τ ∈ Icc s t, site r (P τ) ∈ {z | shCross E (latPt r z) r 1 2 < ENNReal.ofReal b} := fun τ hτ => by
    by_contra hgood
    have hgood' : ENNReal.ofReal b ≤ shCross E (latPt r (site r (P τ))) r 1 2 := not_lt.1 hgood
    have hτv : Icc τ v ⊆ Icc u v := Icc_subset_Icc (hs.trans hτ.1) le_rfl
    have hin : P τ ∈ cbox (latPt r (site r (P τ))) (r * 1) := fun i => by have := abs_site hr (P τ) i; linarith
    have hout : P v ∉ obox (latPt r (site r (P τ))) (r * 2) := fun h => by
      obtain ⟨i, hi⟩ := far (by linarith) (by linarith) (hm τ hτ).2 hPv
      have h1 := h i; have h2 := abs_site hr (P τ) i
      have h3 := abs_sub_le (P v i) (latPt r (site r (P τ)) i) (P τ i)
      rw [abs_sub_comm (latPt r (site r (P τ)) i)] at h3
      linarith
    obtain ⟨s', t', hs', hst', ht', hc⟩ := exists_shCrossing (z := latPt r (site r (P τ))) hE ⟨hτ.2.trans ht, hPE.2.mono hτv⟩ (ne_top_of_le_ne_top hfE (eVariationOn.mono _ hτv)) hr one_pos one_lt_two hin hout
    have hsub : Icc s' t' ⊆ Icc u v := (Icc_subset_Icc hs' ht').trans hτv
    have hN : ∀ x ∈ Icc s' t', l ≤ w (P x) := fun x hx => hl _ (Nrm.cbox_mono 0 (by linarith) (hP.mapsTo (hsub hx)).1)
    obtain ⟨Λ, hΛ⟩ := (isCompact_Icc.image_of_continuousOn (hw.comp_continuousOn (hcont.mono hsub))).bddAbove
    have h1 := (len_weylMet_bounds hE hw hpos hc.curve hc.finite hN fun x hx => hΛ (mem_image_of_mem _ hx)).1
    exact hlt.not_ge (((mul_le_mul_right (hgood'.trans hc.cross_le) _).trans h1).trans (eVariationOn.mono _ hsub))
  have hchain := chain_of_path hst (hcont.mono (Icc_subset_Icc hs ht)) hbad
  obtain ⟨i, hi⟩ := far (by linarith) (by linarith) hfs.le hft
  have hs1 := abs_le.1 (abs_site hr (P s) i); have ht1 := abs_le.1 (abs_site hr (P t) i)
  have h0 := hno _ _ (hbad s (left_mem_Icc.2 hst)) (fun j => by
    have h1 : |P s j| ≤ a + δ / 3 := by simpa using (supD_le_iff (by linarith)).1 hfs.le j
    have h2 := abs_le.1 (abs_site hr (P s) j); have h3 := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith) hchain i
  have e : ∀ x : Space d, latPt r (site r x) i = r * (site r x i : ℝ) := fun _ => rfl
  rw [e] at hs1 ht1
  have h2 : |r * (site r (P s) i : ℝ) - r * (site r (P t) i : ℝ)| < L * r := by
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm]; exact mul_lt_mul_of_pos_right h0 hr
  have h3 := abs_lt.1 h2
  rcases le_abs.1 hi with h | h <;> linarith

/-- the same for the crossing cost -/
theorem le_shCross_of_no_large {E : ExtMetric (Space d)} (hE : Reg E) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {b r a δ l L N : ℝ} (hr : 0 < r) (ha : 0 < a) (hδ : 0 < δ) (haN : a + δ ≤ N)
    (hl : ∀ x ∈ cbox (0 : Space d) N, l ≤ w x) (hrδ : 5 / 2 * r ≤ δ / 3) (hL : L * r ≤ δ / 3 - r)
    (hno : ∀ u v, u ∈ {z | shCross E (latPt r z) r 1 2 < ENNReal.ofReal b} → (∀ i, |latPt r u i| ≤ N + r) →
      ReflTransGen (StepIn {z | shCross E (latPt r z) r 1 2 < ENNReal.ofReal b} SAdj) u v → ∀ i, |(u i : ℝ) - (v i : ℝ)| < L) :
    ENNReal.ofReal l * ENNReal.ofReal b ≤ shCross (weylMet E w) 0 1 a (a + δ) := by
  by_contra h
  obtain ⟨P, ℓ, hP, h0, h1, hlt⟩ := exists_arc_set_lt (not_le.1 h)
  have := le_len_of_no_large hE hw hpos hr ha hδ haN hl hrδ hL hno (hP.isCrossing h0 h1)
  rw [hP.len] at this
  exact hlt.not_ge this

end StrongConfluence.Crs
