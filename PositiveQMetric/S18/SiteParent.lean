import PositiveQMetric.S18.CoverSavings
import PositiveQMetric.S18.NormalizedExit

/-!
# SV-18.4: the parent and middle crossing at a visited site

Lemma 13.29, proof, paper text lines 4199–4207 (PDF p. 79): "At a site
visited by a macroscopic geodesic, take its last radius-r/2 contact before
the first subsequent radius-3r contact following an inner visit. This parent
stays in `K_{z,r}` and is a constrained geodesic there, since `K_{z,r}` lies
inside the macroscopic constraint. If the full outer span is at most
`AH s_r` and the capped witness fails, its middle crossing … admits a
`B`-connection in `K_{z,r}` of cost at most `c` times that length."

* `exists_parent_and_middle`: the first/last-contact times
  `t_in < u < v < t_out` with the exact radii `r/2, r, 2r, 3r` and the two
  shell inclusions, for any continuous radial profile.
* `constrainedGeodesic_restrict`: a subpath of a finite unit-speed
  `A[K]`-geodesic whose image lies in a closed `V ⊆ K` is an `A[V]`-geodesic
  (after clamping its time to obtain a `V`-valued curve).
* `middle_le_of_not_capped`: failure of the literal `CappedWitness` gives
  `B[K](P u, P v) ≤ c (v-u)` for the middle crossing of the parent.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- First time a continuous real function reaches a level from below. -/
theorem exists_first_ge {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : f a < c) (hhit : ∃ t ∈ Icc a b, c ≤ f t) :
    ∃ s ∈ Icc a b, a < s ∧ f s = c ∧ ∀ t ∈ Ico a s, f t < c := by
  let S := Icc a b ∩ f ⁻¹' Ici c
  have hS : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t₁, ht₁, hct₁⟩ := hhit
  have hne : S.Nonempty := ⟨t₁, ht₁, hct₁⟩
  have hbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  have hmem : sInf S ∈ S := hS.csInf_mem hne hbdd
  have hbelow : ∀ t ∈ Ico a (sInf S), f t < c := by
    intro t ht
    by_contra hct
    push Not at hct
    have : sInf S ≤ t := csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, hct⟩
    exact absurd ht.2 (not_lt.mpr this)
  have hcs : c ≤ f (sInf S) := hmem.2
  have has : a < sInf S := by
    rcases eq_or_lt_of_le hmem.1.1 with h | h
    · exact absurd (h ▸ hcs) (not_le.mpr ha)
    · exact h
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc has.le (hf.mono (Icc_subset_Icc le_rfl hmem.1.2))
    ⟨ha.le, hcs⟩
  have hts : t = sInf S := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · exact h
    · exact absurd hft (hbelow t ⟨ht.1, h⟩).ne
  exact ⟨sInf S, hmem.1, has, hts ▸ hft, hbelow⟩

/-- Last time a continuous real function is at or below a level before
ending above it. -/
theorem exists_last_le {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (ha : f a ≤ c) (hb : c < f b) :
    ∃ s ∈ Icc a b, s < b ∧ f s = c ∧ ∀ t ∈ Ioc s b, c < f t := by
  let S := Icc a b ∩ f ⁻¹' Iic c
  have hS : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hmem : sSup S ∈ S := hS.csSup_mem hne hbdd
  have habove : ∀ t ∈ Ioc (sSup S) b, c < f t := by
    intro t ht
    by_contra hct
    push Not at hct
    have : t ≤ sSup S := le_csSup hbdd ⟨⟨hmem.1.1.trans ht.1.le, ht.2⟩, hct⟩
    exact absurd ht.1 (not_lt.mpr this)
  have hsc : f (sSup S) ≤ c := hmem.2
  have hsb : sSup S < b := by
    rcases eq_or_lt_of_le hmem.1.2 with h | h
    · exact absurd (h ▸ hsc) (not_le.mpr hb)
    · exact h
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hsb.le
    (hf.mono (Icc_subset_Icc hmem.1.1 le_rfl)) ⟨hsc, hb.le⟩
  have hts : t = sSup S := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact h.symm
    · exact absurd hft (habove t ⟨h, ht.2⟩).ne'
  exact ⟨sSup S, hmem.1, hsb, hts ▸ hft, habove⟩

/-- The parent `[t_in,t_out]` and middle crossing `[u,v]` after an inner
visit, for an arbitrary continuous radial profile `f`. -/
theorem exists_parent_and_middle {f : ℝ → ℝ} {t₀ L r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Icc t₀ L)) (hvisit : f t₀ < r / 2)
    (hfar : ∃ t ∈ Icc t₀ L, 3 * r ≤ f t) :
    ∃ tin u v tout : ℝ, t₀ ≤ tin ∧ tin < u ∧ u < v ∧ v < tout ∧ tout ≤ L ∧
      f tin = r / 2 ∧ f tout = 3 * r ∧ f u = r ∧ f v = 2 * r ∧
      (∀ t ∈ Icc tin tout, r / 2 ≤ f t ∧ f t ≤ 3 * r) ∧
      (∀ t ∈ Icc u v, r ≤ f t ∧ f t ≤ 2 * r) := by
  obtain ⟨tout, htout, ht₀out, hfout, hbelow3⟩ :=
    exists_first_ge (c := 3 * r) hf (by linarith) hfar
  obtain ⟨tin, htin, htinout, hfin, habove⟩ :=
    exists_last_le (c := r / 2) (hf.mono (Icc_subset_Icc le_rfl htout.2)) ht₀out.le hvisit.le
      (by rw [hfout]; linarith)
  have hfP : ContinuousOn f (Icc tin tout) :=
    hf.mono (Icc_subset_Icc htin.1 htout.2)
  obtain ⟨v, hv, htinv, hfv, hbelow2⟩ :=
    exists_first_ge (c := 2 * r) hfP (by rw [hfin]; linarith) ⟨tout, ⟨htinout.le, le_rfl⟩, by linarith⟩
  obtain ⟨u, hu, huv, hfu, habove1⟩ :=
    exists_last_le (c := r) (hfP.mono (Icc_subset_Icc le_rfl hv.2)) htinv.le
      (by rw [hfin]; linarith) (by rw [hfv]; linarith)
  have htinu : tin < u := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, hfin] at hfu; linarith
    · exact h
  have hvout : v < tout := by
    rcases eq_or_lt_of_le hv.2 with h | h
    · rw [h, hfout] at hfv; linarith
    · exact h
  refine ⟨tin, u, v, tout, htin.1, htinu, huv, hvout, htout.2, hfin, hfout, hfu, hfv, ?_, ?_⟩
  · intro t ht
    constructor
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hfin]
      · exact (habove t ⟨h, ht.2⟩).le
    · rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hfout]
      · exact (hbelow3 t ⟨htin.1.trans ht.1, h⟩).le
  · intro t ht
    constructor
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hfu]
      · exact (habove1 t ⟨h, ht.2⟩).le
    · rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hfv]
      · exact (hbelow2 t ⟨hu.1.trans ht.1, h⟩).le

/-- Congruence of the constrained geodesic predicate on its parameter
interval. -/
theorem constrainedGeodesic_congr {X : Type*} (D : ExtMetric X) (K : Set X)
    {P Q : ℝ → K} {a b : ℝ} (hP : ConstrainedGeodesic D K P a b)
    (hPQ : ∀ t ∈ Icc a b, Q t = P t) : ConstrainedGeodesic D K Q a b := by
  have hab : a ≤ b := hP.1.1
  have heq : EqOn (D.pt ∘ fun t => (Q t : X)) (D.pt ∘ fun t => (P t : X)) (Icc a b) :=
    fun t ht => by simp only [Function.comp_apply, hPQ t ht]
  refine ⟨⟨hab, hP.1.2.congr heq⟩, ?_⟩
  have hlen : D.len (fun t => (Q t : X)) a b = D.len (fun t => (P t : X)) a b :=
    curveLength_congr heq
  rw [hlen, hP.2, hPQ a (left_mem_Icc.mpr hab), hPQ b (right_mem_Icc.mpr hab)]

/-- Unit speed restricts to subintervals and transfers along agreement. -/
theorem hasUnitSpeedOn_restrict {E : Type*} [PseudoEMetricSpace E] {f g : ℝ → E}
    {a b α β : ℝ} (hf : HasUnitSpeedOn f (Icc a b)) (hsub : Icc α β ⊆ Icc a b)
    (hfg : EqOn g f (Icc α β)) : HasUnitSpeedOn g (Icc α β) := by
  intro x hx y hy
  have hset : Icc α β ∩ Icc x y = Icc a b ∩ Icc x y := by
    ext t
    constructor
    · rintro ⟨ht, htxy⟩
      exact ⟨hsub ht, htxy⟩
    · rintro ⟨-, htxy⟩
      exact ⟨⟨hx.1.trans htxy.1, htxy.2.trans hy.2⟩, htxy⟩
  have hvar : eVariationOn g (Icc α β ∩ Icc x y) = eVariationOn f (Icc α β ∩ Icc x y) :=
    eVariationOn.eq_of_eqOn (hfg.mono inter_subset_left)
  rw [hvar, hset]
  exact hf (hsub hx) (hsub hy)

/-- Clamp a time to `[α,β]`. -/
def clampTime (α β t : ℝ) : ℝ := max α (min t β)

theorem clampTime_mem {α β : ℝ} (h : α ≤ β) (t : ℝ) : clampTime α β t ∈ Icc α β :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampTime_eq {α β t : ℝ} (ht : t ∈ Icc α β) : clampTime α β t = t := by
  simp only [clampTime, min_eq_left ht.2, max_eq_right ht.1]

/-- SV-18.4: a subpath of a unit-speed constrained geodesic whose image on
`[α,β]` lies in a closed `V ⊆ K` is, after clamping time, a `V`-valued
`A[V]`-geodesic agreeing with the original path on `[α,β]`. -/
theorem constrainedGeodesic_restrict {X : Type*} (D : ExtMetric X) {K V : Set X}
    (hVK : V ⊆ K) (P : ℝ → K) {L α β : ℝ}
    (hgeo : ConstrainedGeodesic D K P 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ L)
    (hmaps : ∀ t ∈ Icc α β, (P t : X) ∈ V) :
    ∃ Q : ℝ → V, (∀ t ∈ Icc α β, (Q t : X) = P t) ∧ ConstrainedGeodesic D V Q α β := by
  let Q : ℝ → V := fun t => ⟨P (clampTime α β t), hmaps _ (clampTime_mem hαβ t)⟩
  have hQ : ∀ t ∈ Icc α β, (Q t : X) = P t := fun t ht => by
    simp only [Q, clampTime_eq ht]
  refine ⟨Q, hQ, ?_⟩
  have hlenfin : D.len (fun t => (P t : X)) 0 L ≠ ∞ := by
    have h := curveLength_of_hasUnitSpeedOn hunit ⟨le_rfl, hα.trans (hαβ.trans hβ)⟩
      ⟨hα.trans (hαβ.trans hβ), le_rfl⟩
    rw [ExtMetric.len, h]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic D K P α β :=
    constrained_geodesic_subconstraint D (subset_refl K) P hgeo
      (by rw [← hgeo.2]; exact hlenfin) hα hαβ hβ
  let Q' : ℝ → K := fun t => ⟨(Q t : X), hVK (Q t).property⟩
  have hQ' : ConstrainedGeodesic D K Q' α β :=
    constrainedGeodesic_congr D K hsub fun t ht => Subtype.ext (hQ t ht)
  have hfin' : D.internal K (Q' α, Q' β) ≠ ∞ := by
    rw [← hQ'.2]
    have hle : D.len (fun t => (Q' t : X)) α β ≤ D.len (fun t => (P t : X)) 0 L := by
      have heq : D.len (fun t => (Q' t : X)) α β = D.len (fun t => (P t : X)) α β :=
        curveLength_congr fun t ht => by simp only [Function.comp_apply, Q', hQ t ht]
      rw [heq]
      exact curveLength_mono _ hα hβ
    exact ne_top_of_le_ne_top hlenfin hle
  exact constrained_geodesic_subconstraint D hVK Q hQ' hfin' le_rfl hαβ le_rfl

/-- SV-18.4: failure of the literal capped witness at `(z,r)` bounds the
`B[K]` cost of the parent's middle crossing by `c(v-u)`. The parent is
`[t_in,t_out]` from `exists_parent_and_middle`, its length is capped by
`AH s`, and `K_{z,r} ⊆ K`. -/
theorem middle_le_of_not_capped {d : ℕ} (A B : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L : ℝ} {z : Space d}
    {r c s AH tin u v tout : ℝ}
    (hgeo : ConstrainedGeodesic A K P 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hKzr : cappedConstraint z r ⊆ K) (hr : 0 < r) (hc : 0 ≤ c)
    (h0 : 0 ≤ tin) (htu : tin < u) (huv : u < v) (hvt : v < tout) (htL : tout ≤ L)
    (hin : cubicalRadius ((P tin : Space d) - z) = r / 2)
    (hout : cubicalRadius ((P tout : Space d) - z) = 3 * r)
    (hu : cubicalRadius ((P u : Space d) - z) = r)
    (hv : cubicalRadius ((P v : Space d) - z) = 2 * r)
    (hparent : ∀ t ∈ Icc tin tout, r / 2 ≤ cubicalRadius ((P t : Space d) - z) ∧
      cubicalRadius ((P t : Space d) - z) ≤ 3 * r)
    (hmid : ∀ t ∈ Icc u v, r ≤ cubicalRadius ((P t : Space d) - z) ∧
      cubicalRadius ((P t : Space d) - z) ≤ 2 * r)
    (hcap : tout - tin ≤ AH * s)
    (hno : ¬ CappedWitness A B z r c s AH) :
    B.internal K (P u, P v) ≤ ENNReal.ofReal (c * (v - u)) := by
  have hαβ : tin ≤ tout := (htu.trans (huv.trans hvt)).le
  have hmaps : ∀ t ∈ Icc tin tout, (P t : Space d) ∈ cappedConstraint z r := by
    intro t ht
    obtain ⟨h1, h2⟩ := hparent t ht
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Q, hQ, hQgeo⟩ := constrainedGeodesic_restrict A hKzr P hgeo hunit h0 hαβ htL hmaps
  have hsubI : Icc tin tout ⊆ Icc 0 L := Icc_subset_Icc h0 htL
  have huvI : Icc u v ⊆ Icc tin tout := Icc_subset_Icc htu.le hvt.le
  have hu' : u ∈ Icc tin tout := ⟨htu.le, (huv.trans hvt).le⟩
  have hv' : v ∈ Icc tin tout := ⟨(htu.trans huv).le, hvt.le⟩
  have hin' : tin ∈ Icc tin tout := left_mem_Icc.mpr hαβ
  have hout' : tout ∈ Icc tin tout := right_mem_Icc.mpr hαβ
  by_contra hlt
  push Not at hlt
  apply hno
  refine ⟨tin, tout, Q, u, v, hαβ, hQgeo, ?_, ?_, hcap, ?_, ?_, htu.le, huv, hvt.le,
    ?_, ?_, ?_, ?_⟩
  · exact hasUnitSpeedOn_restrict hunit hsubI
      (fun t ht => by simp only [Function.comp_apply, hQ t ht])
  · exact (hcont.mono hsubI).congr fun t ht => hQ t ht
  · rw [hQ tin hin']; exact hin
  · rw [hQ tout hout']; exact hout
  · rw [hQ u hu']; exact hu
  · rw [hQ v hv']; exact hv
  · intro t ht
    rw [hQ t (huvI ht)]
    exact hmid t ht
  · have hlen : A.len (fun t => (Q t : Space d)) u v = ENNReal.ofReal (v - u) := by
      rw [show A.len (fun t => (Q t : Space d)) u v = A.len (fun t => (P t : Space d)) u v from
        curveLength_congr fun t ht => by
          simp only [Function.comp_apply, hQ t (huvI ht)]]
      exact curveLength_of_hasUnitSpeedOn hunit (hsubI hu') (hsubI hv')
    rw [hlen, ← ENNReal.ofReal_mul hc]
    calc ENNReal.ofReal (c * (v - u)) < B.internal K (P u, P v) := hlt
      _ = B.internal K (⟨(Q u : Space d), hKzr (Q u).2⟩, ⟨(Q v : Space d), hKzr (Q v).2⟩) := by
        congr 2 <;> exact Subtype.ext (hQ _ ‹_›).symm
      _ ≤ B.internal (cappedConstraint z r) (Q u, Q v) := B.internal_anti hKzr (Q u) (Q v)

end PositiveQMetric

#print axioms PositiveQMetric.exists_first_ge
#print axioms PositiveQMetric.exists_last_le
#print axioms PositiveQMetric.exists_parent_and_middle
#print axioms PositiveQMetric.constrainedGeodesic_restrict
#print axioms PositiveQMetric.middle_le_of_not_capped
