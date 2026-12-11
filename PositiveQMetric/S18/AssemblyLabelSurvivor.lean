import PositiveQMetric.S18.AssemblyLabelGeometry
import PositiveQMetric.S18.AssemblySceneRecord

/-!
# The survivor scene from label-level data

`i11_survivorSceneA2_of_labels`: the allowed-subset survivor scene for the record's output events
(`i11FullOutputEvent2`), from label-level data. The data are sites, radii and lower crossings,
cubical contact and insertion regions, color separation of the bin, the cover's visits,
Lemma 2.9's lower crossings, S17's insertion obligation, the mesoscopic visit spans (Lemma 13.14)
and the scalar inputs.

The labels' geometry (`labelGeometry_of_cubical`) and the forbidden partners are **derived**:
`s18Forbidden` is the set of sites within the mesoscopic distance `Hsep`, and their number is
bounded by `⌊Λ/(aqS)⌋` (`forbidden_card_le`). The charge intervals come from `label_window` and
are disjoint by color; the span is the first-to-last visit interval of the forbidden ball.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- The forbidden partners of `i` among `S0`: the labels with sites within `Hsep`. -/
def s18Forbidden {d : ℕ} {α : Type*} (S0 : Finset α) (z : α → Space d) (Hsep : ℝ) (i : α) :
    Finset α :=
  S0.filter fun j => cubicalRadius (z j - z i) < Hsep

open Classical in
/-- **The survivor scene from label-level data.** -/
theorem i11_survivorSceneA2_of_labels (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {R : ℝ} (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0)
    (hfin0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hk : 1 ≤ k) (hNk : 2 * k ≤ S0.card)
    -- the labels: sites, radii, cubical regions, color separation of the bin
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i) {gm wm : ℝ}
    (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i})
    (hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    (hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i))
    (hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i))
    (hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0))
    (hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R)
    -- the cover's visits, Lemma 2.9's lower crossings, S17's insertion obligation
    (τ₀ : α → ℝ)
    (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h))
    (hvisit : ∀ i ∈ S0, cubicalRadius
      ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (τ₀ i) - z i) < rad i / 2)
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    (hinsΓ : ∀ i ∈ S0, ∀ x ∈ s18CBall (z i) (gm * rad i), ∀ y ∈ s18CBall (z i) (gm * rad i),
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
        (s18CBall (z i) (wm * rad i)) (x, y) < ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S) (ha : 0 < a)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- the forbidden partners: mesoscopic spans (Lemma 13.14) and the count condition
    {Hsep Λ radM : ℝ} (hradM : ∀ i ∈ S0, rad i ≤ radM)
    (hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧
      ∀ τ ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
        cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) τ - z i)
          ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂)
    (hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card)
    -- the selector, metric and output inputs on allowed subsets
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
        ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
          (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal
        (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (c : ℝ → ℝ) (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b
              c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) -
      δ * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hWeyl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
        (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z'))
          (cappedConstraint (0 : Space p.d) R) (x, y))
    (hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
    (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) (C' δ' : ℝ) (hC' : 0 ≤ C')
    (hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h -
      δ' * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)) :
    Nonempty (S18SurvivorSceneA (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) := by
  have hKc : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  -- the labels' geometry
  obtain ⟨hΓ, hshell, hΓdisj, hend0, hendL, hfar, hsupp, hWK, hsepW⟩ :=
    labelGeometry_of_cubical S0 (s18Forbidden S0 z Hsep) z rad hgm hgw hrad f hsuppf
      (fun i hi j hj hij _ => hcolor i hi j hj hij) x y hxfar hyfar hlo hhi
  -- the common path at unit speed
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p Dr Sel hKc x y hxy hSelRel h hlam0 hM0 hfin0
  set γp : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγp
  set L : ℝ := s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h with hLdef
  have hLL' : (L' : ℝ) = L := by rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < L := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h with hPdef
  have hPγ : ∀ τ, P τ = γp (τ / L) := fun _ => rfl
  obtain ⟨-, -, hunit, -, hPL⟩ :=
    s18_unitPath_of_geodesic (Dr h).toExtMetric x y γp hγc hγK hγ0 hγ1 hLL' hL hspeed hIL P hPγ
  have hPcont : ContinuousOn P (Icc 0 L) :=
    (((ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous).comp
      (continuous_id.div_const L)).continuousOn
  -- the charge intervals of the labels (`label_window`)
  have hwin : ∀ j ∈ S0, ∃ cj ej : ℝ, cj < ej ∧
      Icc cj ej ⊆ {τ | τ ∈ Icc 0 L ∧ P τ ∈ s18CBall (z j) (gm * rad j)} ∧ m j ≤ ej - cj := by
    intro j hj
    have hfar' : ∃ t ∈ Icc (τ₀ j) L, 3 * rad j ≤ cubicalRadius (P t - z j) :=
      ⟨L, ⟨(hτ₀ j hj).2, le_rfl⟩, by rw [hPL]; exact hfar j hj⟩
    exact (label_window (Dr h).toExtMetric P hPcont hunit (z j) (hrad j hj) _ (hΓ j hj)
      (hshell j hj) (hτ₀ j hj) (hvisit j hj) hfar' (hlow j hj)).2
  choose! cw ew hcew hsubw hmw' using hwin
  -- the separation count
  have hF : ∀ i ∈ S0, (s18Forbidden S0 z Hsep i).card ≤ ⌊Λ / (a * q * S)⌋₊ := by
    intro i hi
    obtain ⟨t₁, t₂, ht, htΛ, hspan⟩ := hspanF i hi
    have hℓ : 0 < a * q * S := by positivity
    have hcount := forbidden_card_le (Hsep := Hsep) (Λ := Λ) S0 (z i) z cw ew hℓ
      (fun j hj => (hcew j hj).le)
      (fun j hj => (hmLB j hj).trans (hmw' j hj))
      (fun j hj j' hj' hjj' => by
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have h1 := (hsubw j hj hτ).2
        have h2 := (hsubw j' hj' hτ').2
        have hd : Disjoint (s18CBall (z j) (gm * rad j)) (s18CBall (z j') (gm * rad j')) := by
          refine s18CBall_disjoint ?_
          have := hcolor j hj j' hj' hjj'
          have hr1 := hrad j hj
          have hr2 := hrad j' hj'
          nlinarith
        exact Set.disjoint_left.mp hd h1 h2)
      (fun j hj hji => by
        have hsub := hsubw j hj
        have hin : ∀ τ ∈ Icc (cw j) (ew j), τ ∈ Icc t₁ t₂ := by
          intro τ hτ
          obtain ⟨hτL, hτΓ⟩ := hsub hτ
          refine hspan τ hτL ?_
          have h1 := cubicalRadius_sub_le (P τ) (z j) (z i)
          have h2 : cubicalRadius (P τ - z j) ≤ gm * rad j := hτΓ
          have h3 : gm * rad j ≤ gm * radM :=
            mul_le_mul_of_nonneg_left (hradM j hj) (by linarith)
          linarith
        exact ⟨(hin _ (left_mem_Icc.mpr (hcew j hj).le)).1,
          (hin _ (right_mem_Icc.mpr (hcew j hj).le)).2⟩) ht htΛ
    exact Nat.le_floor hcount
  -- the scene for the full event, then the near-maximal clause
  have hsc := i11_survivorSceneA_full_on_commonPath p Dr Er h hKc S0 k r q f hξ Sel x y hxy hSelRel
    hlam0 hM0 hfin0 hk ⌊Λ / (a * q * S)⌋₊ (s18Forbidden S0 z Hsep) hF hNk hN z rad m hrad
    (fun i => s18CBall (z i) (gm * rad i)) (fun i => s18CBall (z i) (wm * rad i)) hΓ hshell τ₀ hτ₀
    hvisit hfar hlow hΓdisj hend0 hendL hsupp hWK hsepW aI haI hinsΓ hq hS hmcharge hmLB Fof hFof
    hlenD hw mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH
    hinactive herror hrestore hnear hr hWeyl hθL hθu0 hθ hSu hκ
  exact i11_survivorSceneA2_of_full p Dr Er h S0 k r q Sel f U Fof x y c R θ b c1 κ C' δ' S hC' hsc
    hfin0 hSu hnear'

end PositiveQMetric

#print axioms PositiveQMetric.i11_survivorSceneA2_of_labels
