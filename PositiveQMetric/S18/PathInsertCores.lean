import PositiveQMetric.S18.PathInsertBuilders
import PositiveQMetric.S18.AssemblySurvivorAdmissible

/-!
# SV-18: the survivor label cores with insertion at contact times of the common path

Copies (suffix `Pc`) of `S18SurvivorLabelCoreVis` (+ `.data`, `s18_hlab_of_coreVis`),
`S18SurvivorLabelCoreRW` (+ `.f_eq_zero`, `.core`, `s18_hlab_of_coreRW`) and
`S18SurvivorLabelCoreRWS` (+ `.toRW`, `s18_hlab_of_coreRWS`) with `hinsΓ` at contact times of the
common path. In `S18SurvivorLabelCoreRWSPc` the field is split as in Proposition 13.19 item 1:
S17's insertion `hinsE` on an eligible-pair set `elig i` (the field `insertion` of
`S17.SignedLocalContract`) and `heligP`: two interior (two-sided) contact times `τ, τ' ∈ (0, L)`
of the common path in the contact ball give an eligible pair (Lemma 13.23, persistent access).
The common path runs between the menu points, which lie outside every contact region (`hxfar`,
`hyfar`), so these contacts have path on both sides.
-/

namespace PositiveQMetric

section
open Set MeasureTheory
open scoped ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor side's label-level data proper.** -/
structure S18SurvivorLabelCoreVisPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (R : ℝ) (k r : ℕ) (q : ℝ) (f : α → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ C' δ' : ℝ) where
S0 : Finset α
ξ : ℝ
hξ : 0 ≤ ξ
hk : 1 ≤ k
hNk : 2 * k ≤ S0.card
z : α → Space p.d
rad : α → ℝ
m : α → ℝ
hrad : ∀ i ∈ S0, 0 < rad i
gm : ℝ
wm : ℝ
hgm : 2 ≤ gm
hgw : gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i)
hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
τ₀ : α → ℝ
hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R)
    x y h) (τ₀ i) - z i) < rad i / 2
hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i)
aI : α → ℝ
haI : ∀ i ∈ S0, 0 ≤ aI i
hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h), ∀ τ' ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) →
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ' ∈ s18CBall (z i) (gm * rad i) →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ') < ENNReal.ofReal (aI i / 2)
a : ℝ
S : ℝ
hq : 0 < q
hS : 0 < S
ha : 0 < a
hmcharge : ∀ i ∈ S0, aI i ≤ m i
hmLB : ∀ i ∈ S0, a * q * S ≤ m i
Hsep : ℝ
Λ : ℝ
radM : ℝ
hradM : ∀ i ∈ S0, rad i ≤ radM
hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧ ∀ τ ∈ Icc 0 (s18CommonLength Dr
    (cappedConstraint (0 : Space p.d) R) x y h), cubicalRadius ((s18CommonUnitPath Dr Sel
    (cappedConstraint (0 : Space p.d) R) x y h) τ - z i) ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂
hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card
hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z
C : ℝ
Arest : ℝ
inactive : ℝ
δ : ℝ
H : ℝ
hC : 0 < C
hH : 1 ≤ H
hArest0 : 0 ≤ Arest
hrest : Arest ≤ H
hinact0 : 0 ≤ inactive
hinactH : inactive ≤ H
hinactive : inactive < C * (a / 2) / 16
herror : δ / q ≤ C * (a / 2) / 4
hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    (Er h).toExtMetric.internal
    (cappedConstraint (0 : Space p.d) R) (x, y) ≤ ENNReal.ofReal C * (Dr
    h).toExtMetric.weightedDistOn (discountWeight f ξ Z) (cappedConstraint (0 : Space p.d) R)
    (x, y) + ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R
    0 g) b c1 Fof h Z * q * S + 2 * inactive * ((Z.card : ℝ) - s18EvActCount p Dr Er Sel U (fun
    g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S)
hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h
hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h
hθ : θ = a / 2 * k * q
hSu : S = i11RawUnit p c R 0 h
hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))
hξeq : ξ = p.ξ.1
fb : ℝ
hfb : ∀ i z, |f i z| ≤ fb
hCeq : C = C'
hδeq : δ = δ'

open Classical in
/-- **The survivor label data from the core**, a good field and the near-maximal inequality. -/
theorem S18SurvivorLabelCoreVisPc.data {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreVisPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hg : h ∈ s18GoodField p Dr)
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hC' : 0 ≤ C') (hδ'S : 0 ≤ δ' * i11RawUnit p c R 0 h)
    (hnm : ENNReal.ofReal C' * (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (δ' * i11RawUnit p c R 0 h)) :
    ∃ L' : S18SurvivorLabelDataVisPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 := by
  have hpin := s18_pin_eq p Dr hg
  have hcF : ∀ Z, Continuous fun z => ∑ i ∈ Z, f i z := fun Z => continuous_finsetSum _ fun i _ => hf i
  have hw : ∀ Z, Continuous (discountWeight f L.ξ Z ∘ (Dr h).toExtMetric.val) := by
    intro Z
    unfold discountWeight
    exact (Real.continuous_exp.comp (continuous_const.mul (hcF Z))).comp hg.2.2
  have hsum : ∀ (Z : Finset α) z, |∑ i ∈ Z, f i z| ≤ (Z.card : ℝ) * L.fb := by
    intro Z z
    calc |∑ i ∈ Z, f i z| ≤ ∑ i ∈ Z, |f i z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Z, L.fb := Finset.sum_le_sum fun i _ => L.hfb i z
      _ = (Z.card : ℝ) * L.fb := by rw [Finset.sum_const, nsmul_eq_mul]
  have hξ0 : 0 ≤ L.ξ := L.hξ
  have hwm : ∀ Z z, Real.exp (-L.ξ * ((Z.card : ℝ) * L.fb)) ≤ discountWeight f L.ξ Z z := by
    intro Z z
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum Z z)).2
    nlinarith
  have hweq : ∀ Z, (fun z => Real.exp (-p.ξ.1 * Fof Z z)) = discountWeight f L.ξ Z := by
    intro Z
    funext z
    unfold discountWeight
    rw [L.hFof Z z, L.hξeq]
  have hM : ∀ Z, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f L.ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-Fof Z)) 1 0)))
        (Real.exp_pos _) := by
    intro Z
    rw [s18_pinBase_eq p Dr hg (Fof Z)]
    ext ⟨u, v⟩
    simp only [ExtMetric.scale_apply, ExtMetric.weighted_apply]
    rw [hweq Z]
    rfl
  have hWeyl : ∀ Z, (Dr (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-L.ξ * Fof Z z')) (cappedConstraint (0 : Space p.d) R) (x, y) := by
    intro Z
    rw [s18_baseField_eq_weighted p Dr hg (Fof Z), ExtMetric.internal_weighted, L.hξeq]
  have hfin : ∀ Z, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal
      (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
    intro Z
    rw [s18_pinBase_eq p Dr hg (Fof Z), ExtMetric.internal_scale, ExtMetric.internal_weighted]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hwmax : ∀ z ∈ cappedConstraint (0 : Space p.d) R,
        Real.exp (-p.ξ.1 * Fof Z z) ≤ Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb)) := by
      intro z _
      apply Real.exp_le_exp.mpr
      have h1 := (abs_le.mp (hsum Z z)).1
      rw [← L.hFof Z z] at h1
      have hξp : 0 ≤ p.ξ.1 := L.hξeq ▸ hξ0
      nlinarith
    calc (Dr h).toExtMetric.weightedDistOn (fun z => Real.exp (-p.ξ.1 * Fof Z z))
          (cappedConstraint (0 : Space p.d) R) (x, y)
        ≤ (Dr h).toExtMetric.weightedDistOn (fun _ => Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb)))
            (cappedConstraint (0 : Space p.d) R) (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_mono_weight _ hwmax _
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb))) *
            (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_const _ (Real.exp_pos _) x y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  have hLint : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
      ENNReal.ofReal (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) := by
    rw [s18CommonLength, ENNReal.ofReal_toReal hDfin.ne]
  have hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - δ' * L.S) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [L.hSu]
    exact hnear_of_nearMax (Dr h).toExtMetric (Er h).toExtMetric (cappedConstraint (0 : Space p.d) R) x y hC' hδ'S hnm hLint
  have hnear : ENNReal.ofReal (L.C * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - L.δ * L.S) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [L.hCeq, L.hδeq]
    exact hnear'
  exact ⟨{
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
    lam0 := Real.exp (p.ξ.1 * -(sphereAvg h 1 0))
    hlam0 := Real.exp_pos _
    hM0 := hpin
    hfin0 := hDfin
    hk := L.hk
    hNk := L.hNk
    z := L.z
    rad := L.rad
    m := L.m
    hrad := L.hrad
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hyfar := L.hyfar
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := L.hinsΓ
    a := L.a
    S := L.S
    hq := L.hq
    hS := L.hS
    ha := L.ha
    hmcharge := L.hmcharge
    hmLB := L.hmLB
    Hsep := L.Hsep
    Λ := L.Λ
    radM := L.radM
    hradM := L.hradM
    hspanF := L.hspanF
    hN := L.hN
    hFof := L.hFof
    hlenD := hg.2.1
    hw := hw
    mw := fun Z => Real.exp (-L.ξ * ((Z.card : ℝ) * L.fb))
    hmw := fun Z => Real.exp_pos _
    hwm := hwm
    lam := fun Z => Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-Fof Z)) 1 0))
    hlam := fun Z => Real.exp_pos _
    hM := fun Z _ => hM Z
    hfin := fun Z _ => hfin Z
    C := L.C
    Arest := L.Arest
    inactive := L.inactive
    δ := L.δ
    H := L.H
    hC := L.hC
    hH := L.hH
    hArest0 := L.hArest0
    hrest := L.hrest
    hinact0 := L.hinact0
    hinactH := L.hinactH
    hinactive := L.hinactive
    herror := L.herror
    hrestore := L.hrestore
    hnear := hnear
    hr := L.hr
    hWeyl := fun Z _ => hWeyl Z
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hnear' := hnear' }, rfl⟩

open Classical in
/-- **The survivor clause from label cores.** -/
theorem s18_hlab_of_coreVisPc (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C AUp : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hlabC : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodField p D →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreVisPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodField p D) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelDataVisPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ := hω
  have he : (q₁, q₂) ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)) :=
    Finset.mem_product.mpr ⟨hq₁, hq₂⟩
  obtain ⟨b, hb, L, hL0, hunit⟩ := hlabC Sel hSel ε hε R hR hdens ω
    ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ hbad hgood (q₁, q₂) he hnm
  have hDfin : (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
      (⟨pt₁ R q₁, hpt₁ R hR q₁⟩, ⟨pt₂ R q₂, hpt₂ R hR q₂⟩) < ⊤ :=
    hDle.trans_lt ENNReal.ofReal_lt_top
  have hu0 : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg (hc R) (Real.exp_pos _).le
  have hδS : 0 ≤ ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω :=
    mul_nonneg (Real.rpow_nonneg hε.1.le _) hu0
  obtain ⟨L', hS0⟩ := L.data hf hgood hDfin hC.le hδS hnm
  exact ⟨(q₁, q₂), he, b, hb, L', hS0 ▸ hL0, hS0 ▸ hunit⟩

open Classical in
/-- **The survivor side's label-level data with constructed restoration windows.** -/
structure S18SurvivorLabelCoreRWPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (R : ℝ) (k r : ℕ) (q : ℝ) (f : α → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ C' δ' : ℝ) where
S0 : Finset α
ξ : ℝ
hξ : 0 ≤ ξ
hk : 1 ≤ k
hNk : 2 * k ≤ S0.card
z : α → Space p.d
rad : α → ℝ
m : α → ℝ
hrad : ∀ i ∈ S0, 0 < rad i
gm : ℝ
wm : ℝ
hgm : 2 ≤ gm
hgw : gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i)
hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
τ₀ : α → ℝ
hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R)
    x y h) (τ₀ i) - z i) < rad i / 2
hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i)
aI : α → ℝ
haI : ∀ i ∈ S0, 0 ≤ aI i
hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h), ∀ τ' ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) →
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ' ∈ s18CBall (z i) (gm * rad i) →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ') < ENNReal.ofReal (aI i / 2)
a : ℝ
S : ℝ
hq : 0 < q
hS : 0 < S
ha : 0 < a
hmcharge : ∀ i ∈ S0, aI i ≤ m i
hmLB : ∀ i ∈ S0, a * q * S ≤ m i
Hsep : ℝ
Λ : ℝ
radM : ℝ
hradM : ∀ i ∈ S0, rad i ≤ radM
hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧ ∀ τ ∈ Icc 0 (s18CommonLength Dr
    (cappedConstraint (0 : Space p.d) R) x y h), cubicalRadius ((s18CommonUnitPath Dr Sel
    (cappedConstraint (0 : Space p.d) R) x y h) τ - z i) ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂
hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card
hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z
C : ℝ
Arest : ℝ
inactive : ℝ
δ : ℝ
H : ℝ
hC : 0 < C
hH : 1 ≤ H
hArest0 : 0 ≤ Arest
hrest : Arest ≤ H
hinact0 : 0 ≤ inactive
hinactH : inactive ≤ H
hinactive : inactive < C * (a / 2) / 16
herror : δ / q ≤ C * (a / 2) / 4
hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h
hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h
hθ : θ = a / 2 * k * q
hSu : S = i11RawUnit p c R 0 h
hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))
hξeq : ξ = p.ξ.1
fb : ℝ
hfb : ∀ i z, |f i z| ≤ fb
hCeq : C = C'
hδeq : δ = δ'
hUsub : ∀ i ∈ S0, U i ⊆ s18CBall (z i) (wm * rad i)
buffers : α → ℕ → Set (Space p.d)
hbufK : ∀ i ∈ S0, ∀ k, buffers i k ⊆ cappedConstraint (0 : Space p.d) R
wS : α → Space p.d → ℝ
hwS : ∀ i ∈ S0, ∀ w ∈ U i, wS i w = Real.exp (-p.ξ.1 * f i w)
thr : Finset α → α → ℝ
hthr : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z,
    b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr Z i
-- S17's working regions and the windows' data (first and last visits are constructed)
W : α → Set (Space p.d)
hWopen : ∀ i ∈ S0, IsOpen (W i)
hposW : ∀ i ∈ S0, ∀ w, 0 < f i w → w ∈ W i
hxW : ∀ i ∈ S0, (x : Space p.d) ∉ W i
hyW : ∀ i ∈ S0, (y : Space p.d) ∉ W i
hinter : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₃ ∈ Icc (0 : ℝ) 1 →
    τ₁ ≤ τ₂ → τ₂ ≤ τ₃ → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i') → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₃ ∈ closure (W i) → False
hobl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) u ∈ closure (W i) \ W i → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) v ∈ closure (W i) \ W i →
    (∀ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ ∈ closure (W i) → τ ∈ Icc u v) →
    (S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i) (thr Z i) c1
      (IccExtend zero_le_one (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) ∨
    S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i) (ENNReal.ofReal (2 * inactive * q * S))
      (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) ∧
    S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i) (ENNReal.ofReal (2 * Arest * q * S))
      (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)

/-- `f_j` vanishes on the activity region of another label `i` (color separation). -/
theorem S18SurvivorLabelCoreRWPc.f_eq_zero {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    {i j : α} (hi : i ∈ L.S0) (hj : j ∈ L.S0) (hij : i ≠ j) {w : Space p.d} (hw : w ∈ U i) :
    f j w = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hsup
  have h1 : cubicalRadius (w - L.z j) < L.gm * L.rad j := L.hsuppf j hj hsup
  have h2 : cubicalRadius (w - L.z i) ≤ L.wm * L.rad i := L.hUsub i hi hw
  have hdisj : Disjoint (s18CBall (L.z i) (L.wm * L.rad i)) (s18CBall (L.z j) (L.wm * L.rad j)) := by
    refine s18CBall_disjoint ?_
    have := L.hcolor i hi j hj hij
    linarith
  have h3 : L.gm * L.rad j ≤ L.wm * L.rad j :=
    mul_le_mul_of_nonneg_right L.hgw (L.hrad j hj).le
  exact Set.disjoint_left.mp hdisj h2 (show cubicalRadius (w - L.z j) ≤ L.wm * L.rad j by linarith)

open Classical in
/-- **The survivor label core (visiting form) with constructed windows**, at a good realization. -/
theorem S18SurvivorLabelCoreRWPc.core {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hgD : h ∈ s18GoodField p Dr) (hgE : h ∈ s18GoodField p Er)
    (hcomp : ∀ a a', (Er h).toExtMetric (a, a') ≤ ENNReal.ofReal C' * (Dr h).toExtMetric (a, a'))
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤) :
    ∃ L' : S18SurvivorLabelCoreVisPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 := by
  have hcompC : ∀ a a', (Er h).toExtMetric (a, a') ≤
      ENNReal.ofReal L.C * (Dr h).toExtMetric (a, a') := by
    rw [L.hCeq]; exact hcomp
  have hrestore : ∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal L.C * (Dr h).toExtMetric.weightedDistOn (discountWeight f L.ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (2 * L.Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g)
            b c1 Fof h Z * q * L.S + 2 * L.inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * L.S) := by
    intro Z hZ hvis
    have hZS : Z ⊆ L.S0 := hZ.1
    have hvw : ∀ i ∈ Z, ∀ w ∈ U i, discountWeight f p.ξ.1 Z w = L.wS i w := by
      intro i hi w hw
      rw [L.hwS i (hZS hi) w hw]
      unfold discountWeight
      congr 1
      rw [Finset.sum_eq_single i (fun j hj hji => L.f_eq_zero (hZS hi) (hZS hj) (Ne.symm hji) hw)
        (fun hi' => absurd hi hi')]
    rw [L.hξeq]
    exact s18_hrestore_of_firstLast p Dr Er h hgD hgE (isCompact_cappedConstraint _ _) x y hxy Sel
      hSelRel hDfin L.hC.le hcompC f hf L.hfb Z Fof (L.hFof Z) U c R b c1 L.hArest0 L.hinact0
      L.hq.le L.hS.le L.W (fun i hi => L.hWopen i (hZS hi)) (fun i hi => L.hposW i (hZS hi))
      (fun i hi => L.hxW i (hZS hi)) (fun i hi => L.hyW i (hZS hi)) hvis (L.hinter Z hZ hvis)
      L.buffers (fun i hi => L.hbufK i (hZS hi)) L.wS (L.thr Z) hvw (L.hthr Z hZ) (L.hobl Z hZ hvis)
  exact ⟨{
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
    hk := L.hk
    hNk := L.hNk
    z := L.z
    rad := L.rad
    m := L.m
    hrad := L.hrad
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hyfar := L.hyfar
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := L.hinsΓ
    a := L.a
    S := L.S
    hq := L.hq
    hS := L.hS
    ha := L.ha
    hmcharge := L.hmcharge
    hmLB := L.hmLB
    Hsep := L.Hsep
    Λ := L.Λ
    radM := L.radM
    hradM := L.hradM
    hspanF := L.hspanF
    hN := L.hN
    hFof := L.hFof
    C := L.C
    Arest := L.Arest
    inactive := L.inactive
    δ := L.δ
    H := L.H
    hC := L.hC
    hH := L.hH
    hArest0 := L.hArest0
    hrest := L.hrest
    hinact0 := L.hinact0
    hinactH := L.hinactH
    hinactive := L.hinactive
    herror := L.herror
    hr := L.hr
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hξeq := L.hξeq
    fb := L.fb
    hfb := L.hfb
    hCeq := L.hCeq
    hδeq := L.hδeq
    hrestore := hrestore }, rfl⟩

open Classical in
/-- **The survivor clause from label cores with S17's path obligations.** -/
theorem s18_hlab_of_coreRWPc (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C AUp : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodSet p D E C) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelDataVisPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨⟨hgD, hgE⟩, hcomp⟩ := hgood
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ := hω
  have he : (q₁, q₂) ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)) :=
    Finset.mem_product.mpr ⟨hq₁, hq₂⟩
  obtain ⟨b, hb, L, hL0, hunit⟩ := hlabCR Sel hSel ε hε R hR hdens ω
    ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ hbad ⟨⟨hgD, hgE⟩, hcomp⟩ (q₁, q₂) he hnm
  have hDfin : (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
      (⟨pt₁ R q₁, hpt₁ R hR q₁⟩, ⟨pt₂ R q₂, hpt₂ R hR q₂⟩) < ⊤ :=
    hDle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Lc, hSc⟩ := L.core hf hgD hgE hcomp (hxy ε hε R hR _ he)
    (fun g hg => hSel R (q₁, q₂) (hpt₁ R hR q₁) (hpt₂ R hR q₂) g hg) hDfin
  have hu0 : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg (hc R) (Real.exp_pos _).le
  have hδS : 0 ≤ ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω :=
    mul_nonneg (Real.rpow_nonneg hε.1.le _) hu0
  obtain ⟨L', hS0⟩ := Lc.data hf hgD hDfin hC.le hδS hnm
  exact ⟨(q₁, q₂), he, b, hb, L', hS0 ▸ hSc ▸ hL0, hS0 ▸ hSc ▸ hunit⟩

open Classical in
/-- **The survivor side's label-level data with constructed windows and S17's working-event path clause.** -/
structure S18SurvivorLabelCoreRWSPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (R : ℝ) (k r : ℕ) (q : ℝ) (f : α → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ C' δ' : ℝ) where
S0 : Finset α
ξ : ℝ
hξ : 0 ≤ ξ
hk : 1 ≤ k
hNk : 2 * k ≤ S0.card
z : α → Space p.d
rad : α → ℝ
m : α → ℝ
hrad : ∀ i ∈ S0, 0 < rad i
gm : ℝ
wm : ℝ
hgm : 2 ≤ gm
hgw : gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i)
hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
τ₀ : α → ℝ
hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R)
    x y h) (τ₀ i) - z i) < rad i / 2
hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i)
aI : α → ℝ
haI : ∀ i ∈ S0, 0 ≤ aI i
elig : α → Set (Space p.d × Space p.d)
hinsE : ∀ i ∈ S0, ∀ u v : Space p.d, (u, v) ∈ elig i →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (u, v) < ENNReal.ofReal (aI i / 2)
heligP : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h), ∀ τ' ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) →
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ' ∈ s18CBall (z i) (gm * rad i) →
    (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ') ∈ elig i
a : ℝ
S : ℝ
hq : 0 < q
hS : 0 < S
ha : 0 < a
hmcharge : ∀ i ∈ S0, aI i ≤ m i
hmLB : ∀ i ∈ S0, a * q * S ≤ m i
Hsep : ℝ
Λ : ℝ
radM : ℝ
hradM : ∀ i ∈ S0, rad i ≤ radM
hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧ ∀ τ ∈ Icc 0 (s18CommonLength Dr
    (cappedConstraint (0 : Space p.d) R) x y h), cubicalRadius ((s18CommonUnitPath Dr Sel
    (cappedConstraint (0 : Space p.d) R) x y h) τ - z i) ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂
hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card
hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z
C : ℝ
Arest : ℝ
inactive : ℝ
δ : ℝ
H : ℝ
hC : 0 < C
hH : 1 ≤ H
hArest0 : 0 ≤ Arest
hrest : Arest ≤ H
hinact0 : 0 ≤ inactive
hinactH : inactive ≤ H
hinactive : inactive < C * (a / 2) / 16
herror : δ / q ≤ C * (a / 2) / 4
hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h
hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h
hθ : θ = a / 2 * k * q
hSu : S = i11RawUnit p c R 0 h
hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))
hξeq : ξ = p.ξ.1
fb : ℝ
hfb : ∀ i z, |f i z| ≤ fb
hCeq : C = C'
hδeq : δ = δ'
hUsub : ∀ i ∈ S0, U i ⊆ s18CBall (z i) (wm * rad i)
buffers : α → ℕ → Set (Space p.d)
hbufK : ∀ i ∈ S0, ∀ k, buffers i k ⊆ cappedConstraint (0 : Space p.d) R
wS : α → Space p.d → ℝ
hwS : ∀ i ∈ S0, ∀ w ∈ U i, wS i w = Real.exp (-p.ξ.1 * f i w)
thr : Finset α → α → ℝ
hthr : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z,
    b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr Z i
-- S17's working regions and the windows' data (first and last visits are constructed)
W : α → Set (Space p.d)
hWopen : ∀ i ∈ S0, IsOpen (W i)
hposW : ∀ i ∈ S0, ∀ w, 0 < f i w → w ∈ W i
hxW : ∀ i ∈ S0, (x : Space p.d) ∉ W i
hyW : ∀ i ∈ S0, (y : Space p.d) ∉ W i
hinter : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₃ ∈ Icc (0 : ℝ) 1 →
    τ₁ ≤ τ₂ → τ₂ ≤ τ₃ → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i') → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₃ ∈ closure (W i) → False
-- S17's local working event (path clause) and the span of the working regions' visits
B : α → Set (Space p.d)
A : α → ℝ
W₀ : α → ℝ
hW₀ : ∀ i ∈ S0, 0 ≤ W₀ i
hwSb : ∀ i ∈ S0, ∀ w, wS i w ≤ W₀ i
Λw : α → ℝ
hspanS : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i) →
    (Dr h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) τ₁ τ₂ ≤ ENNReal.ofReal (Λw i)
hAΛ : ∀ i ∈ S0, W₀ i * Λw i ≤ A i
hpath : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ P : C(unitInterval, Space p.d),
    (h, P) ∈ S17.localAdmissibleCodes Dr Er (wS i) (B i) (W i) (A i) →
    (h, P) ∈ S17.localPathObligation Dr Er (wS i) (U i) (thr Z i) c1 (f i) (buffers i)
      (ENNReal.ofReal (2 * inactive * q * S)) (ENNReal.ofReal (2 * Arest * q * S))

open Classical in
/-- **S17's working-event path clause gives the obligation on the constructed windows**: the window
code of a first-to-last visit of `closure (W i)` is locally admissible (its `D_h`-length is the base
path's between two visits, `≤ Λw i`; weight `≤ W₀ i`; `W₀ i Λw i ≤ A i`; endpoints outside `W i`;
`E ≤ C'·D` for the `E`-length). -/
def S18SurvivorLabelCoreRWSPc.toRW {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWSPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hcomp : ∀ a a', (Er h).toExtMetric (a, a') ≤ ENNReal.ofReal C' * (Dr h).toExtMetric (a, a')) :
    S18SurvivorLabelCoreRWPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ' where
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
    hk := L.hk
    hNk := L.hNk
    z := L.z
    rad := L.rad
    m := L.m
    hrad := L.hrad
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hyfar := L.hyfar
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := fun i hi τ hτ τ' hτ' h1 h2 => L.hinsE i hi _ _ (L.heligP i hi τ hτ τ' hτ' h1 h2)
    a := L.a
    S := L.S
    hq := L.hq
    hS := L.hS
    ha := L.ha
    hmcharge := L.hmcharge
    hmLB := L.hmLB
    Hsep := L.Hsep
    Λ := L.Λ
    radM := L.radM
    hradM := L.hradM
    hspanF := L.hspanF
    hN := L.hN
    hFof := L.hFof
    C := L.C
    Arest := L.Arest
    inactive := L.inactive
    δ := L.δ
    H := L.H
    hC := L.hC
    hH := L.hH
    hArest0 := L.hArest0
    hrest := L.hrest
    hinact0 := L.hinact0
    hinactH := L.hinactH
    hinactive := L.hinactive
    herror := L.herror
    hr := L.hr
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hξeq := L.hξeq
    fb := L.fb
    hfb := L.hfb
    hCeq := L.hCeq
    hδeq := L.hδeq
    hUsub := L.hUsub
    buffers := L.buffers
    hbufK := L.hbufK
    wS := L.wS
    hwS := L.hwS
    thr := L.thr
    hthr := L.hthr
    W := L.W
    hWopen := L.hWopen
    hposW := L.hposW
    hxW := L.hxW
    hyW := L.hyW
    hinter := L.hinter
    hobl := fun Z hZ hvis i hi u v hu huv hv hu' hv' _ =>
      L.hpath Z hZ hvis i hi (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)
        (s18_admissible_windowCode Dr Er (L.wS i) (L.B i) (L.W i) (L.A i) h
          (s18BasePath Sel (Fof Z) h) hcomp hu huv.le hv (L.hW₀ i (hZ.1 hi))
          (L.hspanS Z hZ hvis i hi u v ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le hu'.1 hv'.1)
          (L.hwSb i (hZ.1 hi)) (L.hAΛ i (hZ.1 hi)) hu'.2 hv'.2)

open Classical in
/-- **The record's survivor clause from survivor cores with S17's working-event path clause.** -/
theorem s18_hlab_of_coreRWSPc (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C AUp : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodSet p D E C) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelDataVisPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b :=
  s18_hlab_of_coreRWPc p c hc hC pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r k θ v₀ κ θb bA c₁ εMax₀ badL hxy
    (fun Sel hSel ε hε R hR hdens ω hω hbad hgood e he hnm => by
      obtain ⟨b, hb, L, h1, h2⟩ := hlabCR Sel hSel ε hε R hR hdens ω hω hbad hgood e he hnm
      exact ⟨b, hb, L.toRW hgood.2, h1, h2⟩)

end

end PositiveQMetric

#print axioms PositiveQMetric.S18SurvivorLabelCoreVisPc.data
#print axioms PositiveQMetric.s18_hlab_of_coreVisPc
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWPc.f_eq_zero
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWPc.core
#print axioms PositiveQMetric.s18_hlab_of_coreRWPc
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWSPc.toRW
#print axioms PositiveQMetric.s18_hlab_of_coreRWSPc
