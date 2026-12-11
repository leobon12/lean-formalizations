import PositiveQMetric.S18.Constrained
import PositiveQMetric.Appendix.A12Compact

/-!
# E-24: two metrics with the same internal distances on an open set (round 4)

If `A` and `A'` have the same internal distances on a set `V`, then
* for curves in `V` continuous in both metrics, lengths agree (BBI 2.3.12 in the form
  `curveLength_eq_iSup_internalEDist`);
* a unit-speed `A`-curve in `V` is 1-Lipschitz, hence continuous, and of unit speed for `A'`;
* constrained internal distances in any `K ⊆ V` agree (A.2's finite-speed formula
  `constrainedSpeedInf_eq_internalEDist`);
* consequently a capped witness of `(A, B)` (Lemma 13.29) is a capped witness of `(A', B')`
  when `(A, A')` and `(B, B')` have the same internal distances on a set containing the capped
  constraint.

This is the deterministic half of the locality of Lemma 13.29's labels. The random half
(PreStrong locality) is applied in `E24LabelLocality.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {α : Type*}

/-- Equal internal distances on `V`. -/
def E24SameInternal (A A' : ExtMetric α) (V : Set α) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, internalEDist (A.pt '' V) (A.pt x) (A.pt y) =
    internalEDist (A'.pt '' V) (A'.pt x) (A'.pt y)

theorem E24SameInternal.symm {A A' : ExtMetric α} {V : Set α} (h : E24SameInternal A A' V) :
    E24SameInternal A' A V := fun x hx y hy => (h x hx y hy).symm

theorem e24_mapsTo_pt {A : ExtMetric α} {V : Set α} {P : ℝ → α} {s : Set ℝ}
    (hV : MapsTo P s V) : MapsTo (A.pt ∘ P) s (A.pt '' V) :=
  fun τ hτ => ⟨P τ, hV hτ, rfl⟩

/-- `A'(P s, P t)` is at most the `A`-length of a continuous `A`-curve in `V`. -/
theorem e24_dist_le_curveLength {A A' : ExtMetric α} {V : Set α} (h : E24SameInternal A A' V)
    {P : ℝ → α} {s t : ℝ} (hst : s ≤ t) (hP : ContinuousOn (A.pt ∘ P) (Icc s t))
    (hV : MapsTo P (Icc s t) V) :
    A' (P s, P t) ≤ curveLength (A.pt ∘ P) s t := by
  have h1 : edist (A'.pt (P s)) (A'.pt (P t)) ≤
      internalEDist (A'.pt '' V) (A'.pt (P s)) (A'.pt (P t)) := edist_le_internalEDist _ _ _
  rw [← h (P s) (hV ⟨le_rfl, hst⟩) (P t) (hV ⟨hst, le_rfl⟩)] at h1
  exact h1.trans (internalEDist_le_curveLength hst hP (e24_mapsTo_pt hV))

/-- Lengths agree for curves in `V` continuous in both metrics. -/
theorem e24_curveLength_eq {A A' : ExtMetric α} {V : Set α} (h : E24SameInternal A A' V)
    {P : ℝ → α} {s t : ℝ} (hP : ContinuousOn (A.pt ∘ P) (Icc s t))
    (hP' : ContinuousOn (A'.pt ∘ P) (Icc s t)) (hV : MapsTo P (Icc s t) V) :
    curveLength (A'.pt ∘ P) s t = curveLength (A.pt ∘ P) s t := by
  rw [curveLength_eq_iSup_internalEDist hP' (e24_mapsTo_pt hV),
    curveLength_eq_iSup_internalEDist hP (e24_mapsTo_pt hV)]
  refine iSup_congr fun q => Finset.sum_congr rfl fun i _ => ?_
  exact (h _ (hV (q.2.2.2 _)) _ (hV (q.2.2.2 _))).symm

/-- A unit-speed continuous `A`-curve in `V` is 1-Lipschitz for `A'`. -/
theorem e24_lipschitz_of_unitSpeed {A A' : ExtMetric α} {V : Set α} (h : E24SameInternal A A' V)
    {P : ℝ → α} {a b : ℝ} (hP : ContinuousOn (A.pt ∘ P) (Icc a b))
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc a b)) (hV : MapsTo P (Icc a b) V) :
    LipschitzOnWith 1 (A'.pt ∘ P) (Icc a b) := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      edist ((A'.pt ∘ P) x) ((A'.pt ∘ P) y) ≤ 1 * edist x y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have h1 := e24_dist_le_curveLength h hxy (hP.mono hsub) (hV.mono_left hsub)
    have h2 : curveLength (A.pt ∘ P) x y = ENNReal.ofReal (y - x) := by
      have hu := hunit hx hy
      rw [inter_eq_right.2 hsub] at hu
      simpa [curveLength] using hu
    rw [h2] at h1
    rw [one_mul, edist_comm x y, edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
    exact h1
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [edist_comm, edist_comm x y]
    exact key y hy x hx hxy

/-- Unit speed transfers. -/
theorem e24_unitSpeed_transfer {A A' : ExtMetric α} {V : Set α} (h : E24SameInternal A A' V)
    {P : ℝ → α} {a b : ℝ} (hP : ContinuousOn (A.pt ∘ P) (Icc a b))
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc a b)) (hV : MapsTo P (Icc a b) V) :
    HasUnitSpeedOn (A'.pt ∘ P) (Icc a b) := by
  have hP' : ContinuousOn (A'.pt ∘ P) (Icc a b) :=
    (e24_lipschitz_of_unitSpeed h hP hunit hV).continuousOn
  intro x hx y hy
  rcases le_or_gt x y with hxy | hxy
  · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hu := hunit hx hy
    rw [inter_eq_right.2 hsub] at hu ⊢
    have he := e24_curveLength_eq h (hP.mono hsub) (hP'.mono hsub) (hV.mono_left hsub)
    simp only [curveLength] at he
    rw [he, hu]
  · have hemp : Icc a b ∩ Icc x y = ∅ := by
      rw [Icc_eq_empty (not_le.2 hxy), inter_empty]
    rw [hemp, eVariationOn.subsingleton _ subsingleton_empty,
      ENNReal.ofReal_of_nonpos (by push_cast; linarith)]

/-- Constrained internal distances in `K ⊆ V` agree (one inequality; apply twice). -/
theorem e24_internal_le_of_sameInternal {A A' : ExtMetric α} {V K : Set α} (hKV : K ⊆ V)
    (h : E24SameInternal A A' V) (x y : α) :
    internalEDist (A'.pt '' K) (A'.pt x) (A'.pt y) ≤
      internalEDist (A.pt '' K) (A.pt x) (A.pt y) := by
  rw [← Appendix.constrainedSpeedInf_eq_internalEDist (A'.pt '' K),
    ← Appendix.constrainedSpeedInf_eq_internalEDist (A.pt '' K)]
  unfold Appendix.constrainedSpeedInf
  refine le_iInf fun c => le_iInf fun Q => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hQ => ?_
  have hmemK : ∀ τ, ((Q τ : A.Space) : α) ∈ K := fun τ => by
    obtain ⟨w, hw, he⟩ := (Q τ).2
    rw [← he]; exact hw
  let Q' : unitInterval → (A'.pt '' K) := fun τ => ⟨((Q τ : A.Space) : α), ⟨_, hmemK τ, rfl⟩⟩
  refine iInf_le_of_le c (iInf_le_of_le Q' (iInf_le_of_le h0 (iInf_le_of_le h1
    (iInf_le_of_le ?_ le_rfl))))
  -- feasibility of `Q'` for `A'`
  let F : ℝ → α := fun τ => ((Q (Set.projIcc 0 1 zero_le_one τ) : A.Space) : α)
  have hFL : LipschitzOnWith c (A.pt ∘ F) (Icc (0 : ℝ) 1) := by
    intro τ hτ τ' hτ'
    have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem _ hτ
    have e2 : Set.projIcc (0 : ℝ) 1 zero_le_one τ' = ⟨τ', hτ'⟩ := Set.projIcc_of_mem _ hτ'
    have hq := hQ ⟨τ, hτ⟩ ⟨τ', hτ'⟩
    rw [Subtype.edist_eq] at hq
    show edist (A.pt (F τ)) (A.pt (F τ')) ≤ c * edist τ τ'
    simp only [F, e1, e2]
    exact hq
  have key : ∀ s t : unitInterval, (s : ℝ) ≤ t →
      edist (Q' s : A'.Space) (Q' t : A'.Space) ≤ c * edist s t := by
    intro s t hst
    have hsub : Icc (s : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc s.2.1 t.2.2
    have hV : MapsTo F (Icc (s : ℝ) t) V := fun τ _ => hKV (hmemK _)
    have hcont : ContinuousOn (A.pt ∘ F) (Icc (s : ℝ) t) := (hFL.mono hsub).continuousOn
    have h1 := e24_dist_le_curveLength h hst hcont hV
    have hFs : F s = ((Q s : A.Space) : α) := by
      show ((Q (Set.projIcc 0 1 zero_le_one (s : ℝ)) : A.Space) : α) = _
      rw [Set.projIcc_val]
    have hFt : F t = ((Q t : A.Space) : α) := by
      show ((Q (Set.projIcc 0 1 zero_le_one (t : ℝ)) : A.Space) : α) = _
      rw [Set.projIcc_val]
    rw [hFs, hFt] at h1
    have h2 : curveLength (A.pt ∘ F) s t ≤ c * ENNReal.ofReal ((t : ℝ) - s) := by
      have hv := (hFL.mono hsub).comp_eVariationOn_le (g := id) (s := Icc (s : ℝ) t)
        (fun _ h => h)
      simpa only [curveLength, Function.comp_id, eVariationOn_id_Icc] using hv
    refine h1.trans (h2.trans_eq ?_)
    rw [Subtype.edist_eq, edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
  intro s t
  show edist (Q' s : A'.Space) (Q' t : A'.Space) ≤ c * edist s t
  rcases le_total (s : ℝ) t with hst | hst
  · exact key s t hst
  · rw [edist_comm, edist_comm s t]
    exact key t s hst

theorem e24_internal_eq_of_sameInternal {A A' : ExtMetric α} {V K : Set α} (hKV : K ⊆ V)
    (h : E24SameInternal A A' V) (x y : α) :
    internalEDist (A'.pt '' K) (A'.pt x) (A'.pt y) =
      internalEDist (A.pt '' K) (A.pt x) (A.pt y) :=
  le_antisymm (e24_internal_le_of_sameInternal hKV h x y)
    (e24_internal_le_of_sameInternal hKV h.symm x y)

/-- **A capped witness (Lemma 13.29) is determined by the internal metrics on a set containing
the capped constraint.** -/
theorem e24_cappedWitness_of_sameInternal {d : ℕ} {A A' B B' : ExtMetric (Space d)}
    {z : Space d} {r c s AH : ℝ} {V : Set (Space d)} (hKV : cappedConstraint z r ⊆ V)
    (hA : E24SameInternal A A' V) (hB : E24SameInternal B B' V)
    (hW : CappedWitness A B z r c s AH) : CappedWitness A' B' z r c s AH := by
  obtain ⟨a, b, P, u, v, hab, ⟨hcurve, hgeo⟩, hunit, hcont, hlen, hPa, hPb, hau, huv, hvb,
    hPu, hPv, hmid, hwit⟩ := hW
  set f : ℝ → Space d := fun t => (P t : Space d) with hf
  have hV : MapsTo f (Icc a b) V := fun t _ => hKV (P t).2
  have hPc : ContinuousOn (A.pt ∘ f) (Icc a b) := hcurve.2
  have hP'c : ContinuousOn (A'.pt ∘ f) (Icc a b) :=
    (e24_lipschitz_of_unitSpeed hA hPc hunit hV).continuousOn
  have hlenEq : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → A'.len f x y = A.len f x y := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · have hsub := Icc_subset_Icc hx.1 hy.2
      exact e24_curveLength_eq hA (hPc.mono hsub) (hP'c.mono hsub) (hV.mono_left hsub)
    · simp only [ExtMetric.len, curveLength_of_ge _ hxy]
  have hint : ∀ (D D' : ExtMetric (Space d)), E24SameInternal D D' V →
      ∀ p : cappedConstraint z r × cappedConstraint z r,
        D'.internal (cappedConstraint z r) p = D.internal (cappedConstraint z r) p := by
    intro D D' hDD' p
    exact e24_internal_eq_of_sameInternal hKV hDD' _ _
  refine ⟨a, b, P, u, v, hab, ⟨⟨hab, hP'c⟩, ?_⟩, e24_unitSpeed_transfer hA hPc hunit hV, hcont,
    hlen, hPa, hPb, hau, huv, hvb, hPu, hPv, hmid, ?_⟩
  · rw [hlenEq a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩, hint A A' hA]
    exact hgeo
  · rw [hlenEq u v ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩, hint B B' hB]
    exact hwit

end PositiveQMetric
