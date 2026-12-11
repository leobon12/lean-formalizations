import PositiveQMetric.S18.AssemblyVisCore
import PositiveQMetric.S18.AssemblySurvivorLabelCoreR
import PositiveQMetric.S18.AssemblyFirstLast

/-!
# Survivor windows constructed as first and last visits

The survivor side's restoration windows `[u, v]` (SV-18.18) are no longer data. For an allowed
output `Z` whose base path (`s18BasePath`, on `[0,1]`) visits every positive support (SV-18.17's
pruning output; the `Vis` chain asks restoration only there), the window of `i ∈ Z` is the first and
last visit of `closure (W i)`, where `W i` is S17's open working region containing `{f_i > 0}`
(`s18_firstLast_window`). The windows are disjoint when the working regions do not interleave along
the base path (`s18_windows_disjoint`), `f_i ≤ 0` off the window (`{f_i > 0} ⊆ W i` and the
endpoints are outside `W i`), and the menu endpoints are the base path's endpoints
(`s18_basePath_ends`). `s18_hrestore_of_firstLast` is `s18_hrestore_of_windows` with these windows;
`S18SurvivorLabelCoreRW` is `S18SurvivorLabelCoreR` without the window fields, and its `.core` gives
the visiting-form core `S18SurvivorLabelCoreVis`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The endpoints of a base path** are the menu endpoints, at a good realization with
`D_h[K](x,y) < ∞`. -/
theorem s18_basePath_ends (p : Parameters) (Dr : Rule p) {α : Type*}
    (h : Distribution p.d) (hgD : h ∈ s18GoodField p Dr)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    (hDfin : (Dr h).toExtMetric.internal K (x, y) < ⊤)
    (f : α → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) {fb : ℝ} (hfb : ∀ i z, |f i z| ≤ fb)
    (Z : Finset α) (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ z, Fof Z z = ∑ i ∈ Z, f i z) :
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) 0 = x ∧
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) 1 = y := by
  set ξ : ℝ := p.ξ.1 with hξdef
  have hξ : 0 ≤ ξ := p.ξ.2.le
  set F := Fof Z with hFdef
  have hsum : ∀ z, |∑ i ∈ Z, f i z| ≤ (Z.card : ℝ) * fb := by
    intro z
    calc |∑ i ∈ Z, f i z| ≤ ∑ i ∈ Z, |f i z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Z, fb := Finset.sum_le_sum fun i _ => hfb i z
      _ = (Z.card : ℝ) * fb := by rw [Finset.sum_const, nsmul_eq_mul]
  set m : ℝ := Real.exp (-ξ * ((Z.card : ℝ) * fb)) with hmdef
  set Mw : ℝ := Real.exp (ξ * ((Z.card : ℝ) * fb)) with hMwdef
  have hm : 0 < m := Real.exp_pos _
  have hMw : 0 < Mw := Real.exp_pos _
  have hwm : ∀ z, m ≤ discountWeight f ξ Z z := by
    intro z
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum z)).2
    nlinarith
  have hwF : ∀ z, Real.exp (-ξ * F z) = discountWeight f ξ Z z := by
    intro z; unfold discountWeight; rw [hFdef, hFof z]
  have hwMF : ∀ z, Real.exp (-ξ * F z) ≤ Mw := by
    intro z
    rw [hwF z]
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum z)).1
    nlinarith
  have hcF : Continuous fun z => ∑ i ∈ Z, f i z := continuous_finsetSum _ fun i _ => hf i
  have hw : Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val) := by
    unfold discountWeight
    exact (Real.continuous_exp.comp (continuous_const.mul hcF)).comp hgD.2.2
  have hpos : ∀ z, 0 < discountWeight f ξ Z z := fun _ => Real.exp_pos _
  have hM : (Dr (s18Pin (addFun h (-F)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) hw hpos).scale
        (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-F)) 1 0))) (Real.exp_pos _) := by
    rw [s18_pinBase_eq p Dr hgD F]
    ext ⟨a, a'⟩
    simp only [ExtMetric.scale_apply, ExtMetric.weighted_apply]
    rw [show (fun z => Real.exp (-p.ξ.1 * F z)) = discountWeight f ξ Z from funext hwF]
  have hfinpin : (Dr (s18Pin (addFun h (-F)))).toExtMetric.internal K (x, y) < ⊤ := by
    rw [s18_pinBase_eq p Dr hgD F, ExtMetric.internal_scale, ExtMetric.internal_weighted]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    calc (Dr h).toExtMetric.weightedDistOn (fun z => Real.exp (-p.ξ.1 * F z)) K (x, y)
        ≤ (Dr h).toExtMetric.weightedDistOn (fun _ => Mw) K (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_mono_weight _ (fun z _ => hwMF z) _
      _ = ENNReal.ofReal Mw * (Dr h).toExtMetric.internal K (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_const _ hMw x y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  set P : ℝ → Space p.d := fun τ => if τ ≤ 0 then (x : Space p.d) else y with hPdef
  have hP0 : P 0 = x := by simp [hPdef]
  have hP1 : P 1 = y := by simp [hPdef]
  obtain ⟨-, -, hγ0, hγ1, -⟩ := i11_hsel_of_basePath p Dr Sel hK x y hxy hSelRel f Z F h
    hgD.2.1 hw hpos hm hwm (Real.exp_pos _) hM hfinpin P hP0 hP1
  exact ⟨hγ0.trans hP0, hγ1.trans hP1⟩

open Classical in
/-- **The survivor restoration bound with windows constructed as first and last visits** of S17's
working regions on the base path of a visiting output. -/
theorem s18_hrestore_of_firstLast (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (hgD : h ∈ s18GoodField p Dr) (hgE : h ∈ s18GoodField p Er)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    (hDfin : (Dr h).toExtMetric.internal K (x, y) < ⊤)
    {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ a b, (Er h).toExtMetric (a, b) ≤ ENNReal.ofReal C * (Dr h).toExtMetric (a, b))
    (f : α → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) {fb : ℝ} (hfb : ∀ i z, |f i z| ≤ fb)
    (Z : Finset α) (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ z, Fof Z z = ∑ i ∈ Z, f i z)
    (U : α → Set (Space p.d)) (c : ℝ → ℝ) (R b c1 : ℝ) {Arest inactive q S : ℝ}
    (hArest : 0 ≤ Arest) (hinact : 0 ≤ inactive) (hq : 0 ≤ q) (hS : 0 ≤ S)
    -- S17's working regions, the visits and non-interleaving on the base path of `Z`
    (W : α → Set (Space p.d)) (hWopen : ∀ i ∈ Z, IsOpen (W i))
    (hposW : ∀ i ∈ Z, ∀ w, 0 < f i w → w ∈ W i)
    (hxW : ∀ i ∈ Z, (x : Space p.d) ∉ W i) (hyW : ∀ i ∈ Z, (y : Space p.d) ∉ W i)
    (hvis : ∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1,
      0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t))
    (hinter : ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 →
      τ₃ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i') →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₃ ∈ closure (W i) → False)
    (buffers : α → ℕ → Set (Space p.d)) (hbufK : ∀ i ∈ Z, ∀ k, buffers i k ⊆ K)
    -- S17's weight and threshold per label, and its path obligation on the window codes
    (wS : α → Space p.d → ℝ) (thr : α → ℝ)
    (hvw : ∀ i ∈ Z, ∀ z ∈ U i, discountWeight f p.ξ.1 Z z = wS i z)
    (hthr : ∀ i ∈ Z, b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr i)
    (hobl : ∀ i ∈ Z, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) u ∈ closure (W i) \ W i →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) v ∈ closure (W i) \ W i →
      (∀ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ ∈ closure (W i) →
        τ ∈ Icc u v) →
      (S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i) (thr i)
        c1 (IccExtend zero_le_one (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) ∨
      S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i)
        (ENNReal.ofReal (2 * inactive * q * S))
        (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) ∧
      S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i)
        (ENNReal.ofReal (2 * Arest * q * S))
        (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) :
    (Er h).toExtMetric.internal K (x, y) ≤
      ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f p.ξ.1 Z) K (x, y) +
        ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1
            Fof h Z * q * S +
          2 * inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S) := by
  obtain ⟨hγ0, hγ1⟩ := s18_basePath_ends p Dr h hgD hK x y hxy Sel hSelRel hDfin f hf hfb Z Fof
    hFof
  set γ : ℝ → Space p.d := IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) with hγdef
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (ContinuousMap.IccExtendCM (s18BasePath Sel (Fof Z) h)).continuous.continuousOn
  have hwin : ∀ i ∈ Z, ∃ ra rb : ℝ, ra < rb ∧ 0 ≤ ra ∧ rb ≤ 1 ∧ γ ra ∈ closure (W i) ∧
      γ rb ∈ closure (W i) ∧ γ ra ∉ W i ∧ γ rb ∉ W i ∧
      ∀ τ ∈ Icc 0 1, γ τ ∈ closure (W i) → τ ∈ Icc ra rb := by
    intro i hi
    obtain ⟨t, ht, hft⟩ := hvis i hi
    exact s18_firstLast_window γ hγc (closure (W i)) (W i) isClosed_closure (hWopen i hi)
      subset_closure (by rw [hγ0]; exact hxW i hi) (by rw [hγ1]; exact hyW i hi) ht
      (hposW i hi _ hft)
  choose! u v huv hu0 hv1 huB hvB huW hvW hall using hwin
  refine s18_hrestore_of_windows p Dr Er h hgD hgE hK x y hxy Sel hSelRel hDfin hC hcomp f hf hfb
    Z Fof hFof U c R b c1 hArest hinact hq hS u v hu0 huv hv1 ?_ ?_ buffers hbufK wS thr hvw hthr
    ?_
  · intro i hi j hj hij
    have hd := s18_windows_disjoint γ (closure (W i)) (closure (W j)) (hu0 i hi) (hv1 i hi)
      (hu0 j hj) (hv1 j hj) (huB i hi) (hvB i hi) (huB j hj) (hvB j hj)
      (hinter i hi j hj hij) (hinter j hj i hi (Ne.symm hij))
    exact hd.mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  · intro i hi τ hτ hτn
    by_contra hpos
    have hpos' : 0 < f i (γ τ) := lt_of_not_ge hpos
    have hW := hposW i hi _ hpos'
    have hin := hall i hi τ hτ (subset_closure hW)
    rcases eq_or_lt_of_le hin.1 with h1 | h1
    · exact huW i hi (by rw [h1]; exact hW)
    rcases eq_or_lt_of_le hin.2 with h2 | h2
    · exact hvW i hi (by rw [← h2]; exact hW)
    exact hτn ⟨h1, h2⟩
  · intro i hi
    exact hobl i hi (u i) (v i) (hu0 i hi) (huv i hi) (hv1 i hi) ⟨huB i hi, huW i hi⟩
      ⟨hvB i hi, hvW i hi⟩ (hall i hi)

open Classical in
/-- **The survivor side's label-level data with constructed restoration windows.** -/
structure S18SurvivorLabelCoreRW (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
hinsΓ : ∀ i ∈ S0, ∀ x ∈ s18CBall (z i) (gm * rad i), ∀ y ∈ s18CBall (z i) (gm * rad i), (Dr
    h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (s18CBall (z i) (wm * rad
    i)) (x, y) < ENNReal.ofReal (aI i / 2)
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
theorem S18SurvivorLabelCoreRW.f_eq_zero {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRW p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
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
theorem S18SurvivorLabelCoreRW.core {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRW p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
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
    ∃ L' : S18SurvivorLabelCoreVis p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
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

end PositiveQMetric

#print axioms PositiveQMetric.s18_basePath_ends
#print axioms PositiveQMetric.s18_hrestore_of_firstLast
#print axioms PositiveQMetric.S18SurvivorLabelCoreRW.f_eq_zero
#print axioms PositiveQMetric.S18SurvivorLabelCoreRW.core
