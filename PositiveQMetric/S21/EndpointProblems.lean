import PositiveQMetric.S21.DefectBudget
import PositiveQMetric.Metric.Weighted
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SV-21.6 and SV-21.14: compact endpoint problems, display (13.38), and the
# common shifted path

Lemma 13.45 and display (13.38), paper p. 95, text lines 5009–5039; the shift
paragraph of Theorem 13.46, p. 96–97, lines 5108–5110. Deterministic parts:

* `s21EndpointSet`: the literal sublevel set
  `K_i(h) = {x ∈ V_i : E_h(x, q_i; U_i) ≤ η S_h}` (actual internal distance in
  the open buffer `U_i`); `s21SetDist F K A B = inf_{x∈A,y∈B} F[K](x,y)`.
* `s21EndpointSet_isCompact` (R5), `s21EndpointSet_diam` (diameter `≤ 2ηS`).
* `s21_endpoint_problem_display`: (13.38) — from the defect budget of SV-21.1
  on the original subarc between the good contacts `x_i = P(t_i) ∈ K_i`, with
  `U_i ⊆ K` and `Δ + 4ηS ≤ δS`: `L := D[K](K₁,K₂) ≤ t₂ - t₁` and
  `E[K](K₁,K₂) ≥ C L - δS`, for **every** pair `u_i ∈ K_i` (infimum).
* `s21_setDist_lower_of_crossing`: the collar crossing lower bound `L ≥ ℓ₀S`.
* `s21EndpointSet_congr`, `s21_internal_weyl_eq_of_one_on`: endpoint sets
  are unchanged by a Weyl perturbation equal to `0` on the buffer `U_i`
  (SV-21.7/.14 invariance).
* `s21_setDist_weyl_mono`: `L_{h+f} ≥ L_h` for `f ≥ 0` (SV-21.14).
* `s21_visited_card_le`: disjoint own-region charges of size `≥ a q S` on one
  curve of length `≤ M S` give `|V(h)| ≤ M/(a q)` (SV-21.14).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X : Type*}

/-- SV-21.6: the compact endpoint set `{x ∈ V : F(x, q; U) ≤ r}`. -/
def s21EndpointSet (F : ExtMetric X) (V U : Set X) (q : X) (r : ℝ) : Set X :=
  {x | x ∈ V ∧ internalEDist (F.pt '' U) (F.pt x) (F.pt q) ≤ ENNReal.ofReal r}

/-- The constrained set-to-set distance `F[K](A,B)`. -/
def s21SetDist (F : ExtMetric X) (K A B : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, internalEDist (F.pt '' K) (F.pt x) (F.pt y)

theorem s21EndpointSet_subset (F : ExtMetric X) (V U : Set X) (q : X) (r : ℝ) :
    s21EndpointSet F V U q r ⊆ V := fun _ hx => hx.1

/-- R5: with Euclidean-compact collar and intrinsic lower semicontinuity of
`x ↦ F(x,q;U)` on it (Proposition 12.11 / §13.1), the endpoint set is compact. -/
theorem s21EndpointSet_isCompact [TopologicalSpace X] (F : ExtMetric X) {V U : Set X}
    (q : X) (r : ℝ) (hV : IsCompact V)
    (hlsc : LowerSemicontinuousOn (fun x => internalEDist (F.pt '' U) (F.pt x) (F.pt q)) V) :
    IsCompact (s21EndpointSet F V U q r) :=
  hlsc.isCompact_inter_preimage_Iic hV (ENNReal.ofReal r)

/-- Each endpoint set has `F(·,·;U)`-diameter at most `2r`. -/
theorem s21EndpointSet_diam (F : ExtMetric X) {V U : Set X} {q : X} {r : ℝ}
    {u v : X} (hu : u ∈ s21EndpointSet F V U q r) (hv : v ∈ s21EndpointSet F V U q r) :
    internalEDist (F.pt '' U) (F.pt u) (F.pt v) ≤ ENNReal.ofReal (2 * r) := by
  have hr : 0 ≤ r ∨ r < 0 := le_or_gt 0 r
  calc internalEDist (F.pt '' U) (F.pt u) (F.pt v)
      ≤ internalEDist (F.pt '' U) (F.pt u) (F.pt q) +
          internalEDist (F.pt '' U) (F.pt q) (F.pt v) := internalEDist_triangle _ _ _ _
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
        rw [internalEDist_comm _ (F.pt q)]
        exact add_le_add hu.2 hv.2
    _ = ENNReal.ofReal (2 * r) := by
        rcases hr with hr | hr
        · rw [← ENNReal.ofReal_add hr hr]; ring_nf
        · rw [ENNReal.ofReal_of_nonpos hr.le, ENNReal.ofReal_of_nonpos (by linarith)]; simp

/-- **Display (13.38), SV-21.6.** `P` is a unit-speed constrained competitor
path on `[0,L₀]` inside `K` with endpoint defect `Δ`; the good contacts
`P t₁`, `P t₂` (`t₁ < t₂`) lie in the endpoint sets `K₁`, `K₂` built in the
buffers `U_i ⊆ K` with radius `ηS`. If `Δ + 4ηS ≤ δS`, then
`L = D[K](K₁,K₂) ≤ t₂ - t₁` and `E[K](u₁,u₂) ≥ C L - δS` for all `u_i ∈ K_i`,
hence for the infimum `E[K](K₁,K₂)`. Only SV-21.1 on the single subinterval
is used; no goodness of every time is needed. -/
theorem s21_endpoint_problem_display (D E : ExtMetric X) (K : Set X) (P : ℝ → K)
    {L₀ C Δ η S δ : ℝ} (hC : 0 < C) (hΔ : 0 ≤ Δ)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : X)) 0 L₀)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L₀))
    (hnear : C * L₀ - Δ ≤ (E.internal K (P 0, P L₀)).toReal)
    {V₁ V₂ U₁ U₂ : Set X} (hU₁ : U₁ ⊆ K) (hU₂ : U₂ ⊆ K) {q₁ q₂ : X}
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ ≤ L₀)
    (hx₁ : (P t₁ : X) ∈ s21EndpointSet E V₁ U₁ q₁ (η * S))
    (hx₂ : (P t₂ : X) ∈ s21EndpointSet E V₂ U₂ q₂ (η * S))
    (hηS : 0 ≤ η * S) (hδ : Δ + 4 * (η * S) ≤ δ * S) :
    s21SetDist D K (s21EndpointSet E V₁ U₁ q₁ (η * S)) (s21EndpointSet E V₂ U₂ q₂ (η * S)) ≤
        ENNReal.ofReal (t₂ - t₁) ∧
      ENNReal.ofReal (C * (s21SetDist D K (s21EndpointSet E V₁ U₁ q₁ (η * S))
          (s21EndpointSet E V₂ U₂ q₂ (η * S))).toReal - δ * S) ≤
        s21SetDist E K (s21EndpointSet E V₁ U₁ q₁ (η * S)) (s21EndpointSet E V₂ U₂ q₂ (η * S)) := by
  set K₁ := s21EndpointSet E V₁ U₁ q₁ (η * S)
  set K₂ := s21EndpointSet E V₂ U₂ q₂ (η * S)
  -- the competitor side: the original subarc connects the two sets
  have hDsub : D.internal K (P t₁, P t₂) ≤ ENNReal.ofReal (t₂ - t₁) := by
    have hcurve : D.IsCurve (fun t => (P t : X)) t₁ t₂ :=
      ⟨ht.le, hP.2.mono (Icc_subset_Icc ht₁ ht₂)⟩
    calc D.internal K (P t₁, P t₂) ≤ D.len (fun t => (P t : X)) t₁ t₂ :=
          D.internal_le_len K hcurve (fun t _ => (P t).property)
      _ = ENNReal.ofReal (t₂ - t₁) :=
          curveLength_of_hasUnitSpeedOn hunit ⟨ht₁, ht.le.trans ht₂⟩ ⟨ht₁.trans ht.le, ht₂⟩
  have hLle : s21SetDist D K K₁ K₂ ≤ ENNReal.ofReal (t₂ - t₁) :=
    (iInf₂_le _ hx₁).trans ((iInf₂_le _ hx₂).trans hDsub)
  refine ⟨hLle, ?_⟩
  have hLreal : (s21SetDist D K K₁ K₂).toReal ≤ t₂ - t₁ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLle
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)] at this
  -- the defect of the single subinterval
  have hdef : C * (t₂ - t₁) - (E.internal K (P t₁, P t₂)).toReal ≤ Δ := by
    have h := finite_defect_budget_of_unitSpeed D E K P hC hΔ hCE hP hunit hnear
      ({()} : Finset Unit) (fun _ => t₁) (fun _ => t₂)
      (fun _ _ => ⟨ht₁, ht, ht₂⟩) (fun i hi j hj hij => absurd (Subsingleton.elim i j) hij)
    simpa using h
  have hfin : E.internal K (P t₁, P t₂) ≠ ⊤ :=
    s21_subarc_internal_ne_top D E K P hC hCE hP hunit ⟨ht₁, ht.le.trans ht₂⟩
      ⟨ht₁.trans ht.le, ht₂⟩
  refine le_iInf₂ fun u₁ hu₁ => le_iInf₂ fun u₂ hu₂ => ?_
  by_cases htop : internalEDist (E.pt '' K) (E.pt u₁) (E.pt u₂) = ⊤
  · rw [htop]; exact le_top
  have hside (U V : Set X) (q x u : X) (hUK : U ⊆ K)
      (hx : x ∈ s21EndpointSet E V U q (η * S)) (hu : u ∈ s21EndpointSet E V U q (η * S)) :
      internalEDist (E.pt '' K) (E.pt x) (E.pt u) ≤ ENNReal.ofReal (2 * (η * S)) :=
    (internalEDist_anti (image_mono hUK) _ _).trans (s21EndpointSet_diam E hx hu)
  have htri : E.internal K (P t₁, P t₂) ≤
      ENNReal.ofReal (2 * (η * S)) + internalEDist (E.pt '' K) (E.pt u₁) (E.pt u₂) +
        ENNReal.ofReal (2 * (η * S)) := by
    change internalEDist (E.pt '' K) (E.pt (P t₁ : X)) (E.pt (P t₂ : X)) ≤ _
    calc internalEDist (E.pt '' K) (E.pt (P t₁ : X)) (E.pt (P t₂ : X))
        ≤ internalEDist (E.pt '' K) (E.pt (P t₁ : X)) (E.pt u₁) +
            internalEDist (E.pt '' K) (E.pt u₁) (E.pt (P t₂ : X)) := internalEDist_triangle _ _ _ _
      _ ≤ internalEDist (E.pt '' K) (E.pt (P t₁ : X)) (E.pt u₁) +
            (internalEDist (E.pt '' K) (E.pt u₁) (E.pt u₂) +
              internalEDist (E.pt '' K) (E.pt u₂) (E.pt (P t₂ : X))) :=
          add_le_add le_rfl (internalEDist_triangle _ _ _ _)
      _ ≤ _ := by
          rw [← add_assoc]
          refine add_le_add (add_le_add (hside U₁ V₁ q₁ _ _ hU₁ hx₁ hu₁) le_rfl) ?_
          exact hside U₂ V₂ q₂ _ _ hU₂ hu₂ hx₂
  have hreal : (E.internal K (P t₁, P t₂)).toReal ≤
      4 * (η * S) + (internalEDist (E.pt '' K) (E.pt u₁) (E.pt u₂)).toReal := by
    have h := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, htop⟩,
        ENNReal.ofReal_ne_top⟩) htri
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, htop⟩)
      ENNReal.ofReal_ne_top, ENNReal.toReal_add ENNReal.ofReal_ne_top htop] at h
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    linarith
  have hgoal : C * (s21SetDist D K K₁ K₂).toReal - δ * S ≤
      (internalEDist (E.pt '' K) (E.pt u₁) (E.pt u₂)).toReal := by
    have h1 : C * (s21SetDist D K K₁ K₂).toReal ≤ C * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_left hLreal hC.le
    linarith
  calc ENNReal.ofReal (C * (s21SetDist D K K₁ K₂).toReal - δ * S)
      ≤ ENNReal.ofReal (internalEDist (E.pt '' K) (E.pt u₁) (E.pt u₂)).toReal :=
        ENNReal.ofReal_le_ofReal hgoal
    _ = _ := ENNReal.ofReal_toReal htop

/-- SV-21.6: a common lower crossing bound between the collars gives
`L = D[K](K₁,K₂) ≥ ℓ₀ S` (Lemma 13.2's crossing quantile on the event). -/
theorem s21_setDist_lower_of_crossing (D E : ExtMetric X) (K : Set X) {V₁ V₂ U₁ U₂ : Set X}
    {q₁ q₂ : X} {r : ℝ} {m : ℝ≥0∞}
    (hcross : ∀ x ∈ V₁, ∀ y ∈ V₂, m ≤ internalEDist (D.pt '' K) (D.pt x) (D.pt y)) :
    m ≤ s21SetDist D K (s21EndpointSet E V₁ U₁ q₁ r) (s21EndpointSet E V₂ U₂ q₂ r) :=
  le_iInf₂ fun x hx => le_iInf₂ fun y hy => hcross x hx.1 y hy.1

/-- Endpoint sets depend only on the internal distances on the collar. -/
theorem s21EndpointSet_congr (F F' : ExtMetric X) {V U : Set X} {q : X} {r : ℝ}
    (h : ∀ x ∈ V, internalEDist (F'.pt '' U) (F'.pt x) (F'.pt q) =
      internalEDist (F.pt '' U) (F.pt x) (F.pt q)) :
    s21EndpointSet F' V U q r = s21EndpointSet F V U q r := by
  ext x
  constructor
  · rintro ⟨hx, hle⟩; exact ⟨hx, (h x hx) ▸ hle⟩
  · rintro ⟨hx, hle⟩; exact ⟨hx, (h x hx).symm ▸ hle⟩

/-- SV-21.7/.14 invariance: if the Weyl weight equals one on the open buffer
`U` (the perturbation vanishes there), the weighted metric has the same actual
internal distances in `U`. Hence the endpoint sets are unchanged. -/
theorem s21_internal_weyl_eq_of_one_on (F : ExtMetric X) (w : X → ℝ)
    (hw : Continuous (w ∘ F.val)) (hpos : ∀ x, 0 < w x) (U : Set X)
    (h1 : ∀ x ∈ U, w x = 1) (x y : U) :
    (F.weighted w hw hpos).internal U (x, y) = F.internal U (x, y) := by
  rw [F.internal_weighted w hw hpos U x y,
    F.weightedDistOn_congr_weight U (v := fun _ => (1 : ℝ)) h1,
    F.weightedDistOn_const U one_pos, ENNReal.ofReal_one, one_mul]

/-- SV-21.14: a nonnegative perturbation (`w ≥ 1`) cannot decrease the
constrained endpoint-set distance: `L_{h+f} ≥ L_h`. Stated on the weighted
distances with weight `w` versus the constant weight `1` (= the actual
constrained length metric, `weightedDistOn_const`). -/
theorem s21_setDist_weyl_mono (F : ExtMetric X) (w : X → ℝ) (K A B : Set X)
    (hw : ∀ x ∈ K, 1 ≤ w x) :
    (⨅ x ∈ A, ⨅ y ∈ B, F.weightedDistOn (fun _ => (1 : ℝ)) K (x, y)) ≤
      ⨅ x ∈ A, ⨅ y ∈ B, F.weightedDistOn w K (x, y) := by
  gcongr with x hx y hy
  exact F.weightedDistOn_mono_weight K hw (x, y)

/-- **SV-21.14, visited universe.** Labels visited by the common selected path
each own a measurable time charge `H i ⊆ [0,T]` of size `≥ a q S` (an untouched
own-region gap crossing), with pairwise disjoint charges; the path has length
`T ≤ M S`. Then `|V(h)| ≤ M/(a q)`. -/
theorem s21_visited_card_le {ι : Type*} (Vis : Finset ι) (H : ι → Set ℝ)
    {T a q S M : ℝ} (hT0 : 0 ≤ T) (ha : 0 < a) (hq : 0 < q) (hS : 0 < S) (hTM : T ≤ M * S)
    (hHm : ∀ i ∈ Vis, MeasurableSet (H i)) (hHsub : ∀ i ∈ Vis, H i ⊆ Icc 0 T)
    (hdisj : (↑Vis : Set ι).PairwiseDisjoint H)
    (hcharge : ∀ i ∈ Vis, ENNReal.ofReal (a * q * S) ≤ volume (H i)) :
    (Vis.card : ℝ) ≤ M / (a * q) := by
  have hsum : ∑ i ∈ Vis, volume (H i) ≤ ENNReal.ofReal T := by
    rw [← measure_biUnion_finset hdisj hHm]
    calc volume (⋃ i ∈ Vis, H i) ≤ volume (Icc (0 : ℝ) T) :=
          measure_mono (iUnion₂_subset hHsub)
      _ = ENNReal.ofReal T := by rw [Real.volume_Icc, sub_zero]
  have hlow : (Vis.card : ℝ≥0∞) * ENNReal.ofReal (a * q * S) ≤ ENNReal.ofReal T := by
    calc (Vis.card : ℝ≥0∞) * ENNReal.ofReal (a * q * S)
        = ∑ _i ∈ Vis, ENNReal.ofReal (a * q * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Vis, volume (H i) := Finset.sum_le_sum hcharge
      _ ≤ _ := hsum
  have hreal : (Vis.card : ℝ) * (a * q * S) ≤ M * S := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h
    rw [ENNReal.toReal_ofReal hT0] at h
    linarith
  rw [le_div_iff₀ (mul_pos ha hq)]
  have : (Vis.card : ℝ) * (a * q) * S ≤ M * S := by linarith
  exact le_of_mul_le_mul_right this hS

/-- **SV-21.6, good contacts in the two bands.** If the competitor path spends
the time intervals `[u₁,v₁]` and `[u₂,v₂]` (`v₁ ≤ u₂`) inside the separated
radial bands `V₁`, `V₂`, each of length at least `a₀S` (unit speed: the common
crossing lower bound), and the bad set has outer measure `< a₀S`
(`10Δ/C < a₀S` from SV-21.2), then there are good times `t₁ < t₂` with
`P t_i ∈ V_i`. -/
theorem s21_good_contacts_in_bands {Y : Type*} (P : ℝ → Y) (Bad : Set ℝ) {V₁ V₂ : Set Y}
    {u₁ v₁ u₂ v₂ m : ℝ} (hv₁u₂ : v₁ < u₂)
    (h₁ : MapsTo P (Icc u₁ v₁) V₁) (h₂ : MapsTo P (Icc u₂ v₂) V₂)
    (hlen₁ : m ≤ v₁ - u₁) (hlen₂ : m ≤ v₂ - u₂) (hbad : volume Bad < ENNReal.ofReal m) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ t₁ ∉ Bad ∧ t₂ ∉ Bad ∧ t₁ ∈ Icc u₁ v₁ ∧ t₂ ∈ Icc u₂ v₂ ∧
      P t₁ ∈ V₁ ∧ P t₂ ∈ V₂ := by
  have hgood (u v : ℝ) (hlen : m ≤ v - u) : ∃ t ∈ Icc u v, t ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : Icc u v ⊆ Bad := fun t ht => hall t ht
    have := (measure_mono hsub).trans_lt hbad
    rw [Real.volume_Icc] at this
    have h' := (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
    linarith
  obtain ⟨t₁, ht₁, hb₁⟩ := hgood u₁ v₁ hlen₁
  obtain ⟨t₂, ht₂, hb₂⟩ := hgood u₂ v₂ hlen₂
  exact ⟨t₁, t₂, (ht₁.2.trans_lt hv₁u₂).trans_le ht₂.1, hb₁, hb₂, ht₁, ht₂, h₁ ht₁, h₂ ht₂⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21EndpointSet_isCompact
#print axioms PositiveQMetric.s21EndpointSet_diam
#print axioms PositiveQMetric.s21_endpoint_problem_display
#print axioms PositiveQMetric.s21_setDist_lower_of_crossing
#print axioms PositiveQMetric.s21EndpointSet_congr
#print axioms PositiveQMetric.s21_internal_weyl_eq_of_one_on
#print axioms PositiveQMetric.s21_setDist_weyl_mono
#print axioms PositiveQMetric.s21_visited_card_le
#print axioms PositiveQMetric.s21_good_contacts_in_bands
