import PositiveQMetric.S18.C7CoreChain
import PositiveQMetric.S18.C7Rev2

/-!
# C7-Core (3/5): the retyped survivor core of field 4 (QAUDIT-9 §J2, §K, §K′1, §L)

`S18SurvivorLabelCoreRWSPdC6` is `S18SurvivorLabelCoreRWSPd` (`PathInsertCoresD.lean:2004`) with the
field changes of §J2 and §K′1, every other field verbatim:

* `hgw : 2·gm ≤ wm`; `hxfar : 2·gm·rad i < ρ(x − z i)`; `hyfar : max (2·gm·rad i) (3·rad i) < ρ(y − z i)`;
* **far-gap `heligD`**: only entrance contacts whose gap `[σ, τ)` starts at `2·gm·rad i ≤ ρ(P σ − z i)`;
* **outer charged shell** (§K′1): `mO`, `hlowO` (lower crossing of `[8·rad, 16·rad]`), `hmOLB : a·q·S ≤ mO`;
* **discounted span** (O12-Span): `hspanS` bounds the `e^{−ξ F_Z}`-weighted `D_h`-length (the conclusion
  of the proved `t18o12_weightedSpan_base`), `hAΛ : Λw i ≤ A i`; `W₀`, `hW₀`, `hwSb` removed and replaced
  by `hwSle : wS i ≤ e^{−ξ f_i}` (S17's weight is the label's own discount weight; §J2 left S17's weight
  unbounded once `W₀` is gone, which `.toRWF` needs — see the report, IMPRECISE).

Restoration (§L, Q1): the core's `hpath` already costs restoration in `E` at the evaluated field `h`
(`S17.localPathObligation Dr Er …` at `(h, P)`), i.e. the paper's "original `E`" (4443–4445); no change.

C7 instantiates it at `rad i = t18c4radR i / 2`, `gm = 4`, `wm = 2·K.wm` (`c7core_instance_ok`): then
`gm·rad = 2r` (contacts), `2·gm·rad = 4r` (far-gap starts and path ends), `8·rad = 4r` (outer shell
`[4r, 8r]`), `2·gm ≤ wm` reads `8 ≤ 2·K.wm`.

* `c7c_admissible_windowCodeW` — window admissibility from a **weighted** length bound;
* `S18SurvivorLabelCoreRWSPdC6.toRWF` — the core gives the far-gap chain's `S18SurvivorLabelCoreRWPdF`
  (its `hobl` from `hspanS`, `hwSle`, `hinter`, `hposW`), hence the existing survivor scene.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-- **Admissibility of a window code from a weighted length bound** (the discounted-span form of
`s18_admissible_windowCode`): on a window `[u, v] ⊆ [0, 1]` of a curve `γ`, if the `w'`-weighted
`D`-length is `≤ Λ ≤ A`, `w ≤ w'` and `w' ≥ m > 0` along the window, `E ≤ C·D`, and the endpoints are
outside `W`, then the window code is locally admissible for the weight `w` and budget `A`. -/
theorem c7c_admissible_windowCodeW {S X : Type*} [MeasurableSpace S] [MetricSpace X]
    (D E : S → LSCMetric X) (w w' : X → ℝ) (B W : Set X) (A : ℝ) (s : S) (γ : C(unitInterval, X))
    {C : ℝ} (hcomp : ∀ x y, (E s).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D s).toExtMetric (x, y))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {Λ m : ℝ} (hm : 0 < m)
    (hlen : (D s).toExtMetric.weightedLen w' (IccExtend zero_le_one γ) u v ≤ ENNReal.ofReal Λ)
    (hww' : ∀ τ ∈ Icc u v, w (IccExtend zero_le_one γ τ) ≤ w' (IccExtend zero_le_one γ τ))
    (hm' : ∀ τ ∈ Icc u v, m ≤ w' (IccExtend zero_le_one γ τ)) (hA : Λ ≤ A)
    (hend0 : IccExtend zero_le_one γ u ∉ W) (hend1 : IccExtend zero_le_one γ v ∉ W) :
    (s, s18WindowCode γ u v) ∈ S17.localAdmissibleCodes D E w B W A := by
  set P : ℝ → X := IccExtend zero_le_one γ with hP
  set code : C(unitInterval, X) := s18WindowCode γ u v with hcodedef
  have hcode : ∀ σ : unitInterval, code σ = P (u + (σ : ℝ) * (v - u)) := fun σ => rfl
  set g : ℝ → X := IccExtend zero_le_one code with hg
  set φ : ℝ → ℝ := fun σ => u + σ * (v - u) with hφ
  have hext : EqOn g (P ∘ φ) (Icc 0 1) := by
    intro σ hσ
    simp only [hg, Function.comp_apply]
    rw [IccExtend_of_mem zero_le_one _ hσ, hcode]
  have hmono : MonotoneOn φ (Icc 0 1) := by
    intro a _ c _ hac; simp only [hφ]; nlinarith
  have hφc : ContinuousOn φ (Icc 0 1) := by fun_prop
  set M := (D s).toExtMetric with hM
  -- the `D`-length of the window is finite (`w' ≥ m > 0`)
  have hPfin : M.len P u v < ⊤ := by
    have h1 : ENNReal.ofReal m * LQGMetric.MetricGeometry.curveLength (M.pt ∘ P) u v ≤
        ENNReal.ofReal Λ :=
      (ofReal_mul_curveLength_le_weightedLength (w := w' ∘ M.val) huv
        (fun τ hτ => hm' τ hτ)).trans hlen
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    change LQGMetric.MetricGeometry.curveLength (M.pt ∘ P) u v = ⊤ at htop
    rw [htop, ENNReal.mul_top (by simpa using hm)] at h1
    exact absurd h1 (not_le.mpr ENNReal.ofReal_lt_top)
  have hlenD : M.len g 0 1 = M.len P u v := by
    unfold ExtMetric.len
    rw [LQGMetric.MetricGeometry.curveLength_congr (fun σ hσ => by
      simp only [Function.comp_apply]; rw [hext hσ])]
    change LQGMetric.MetricGeometry.curveLength ((M.pt ∘ P) ∘ φ) 0 1 = _
    rw [LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one hφc
      hmono]
    simp only [hφ, zero_mul, add_zero, one_mul, add_sub_cancel]
  have hDfin : M.len g 0 1 < ⊤ := by rw [hlenD]; exact hPfin
  have hEfin : (E s).toExtMetric.len g 0 1 < ⊤ :=
    (s18_len_le_of_comparison _ _ hcomp g 0 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin)
  have hbudget : M.weightedLen w g 0 1 ≤ ENNReal.ofReal A := by
    unfold ExtMetric.weightedLen
    rw [HigherDimLQGMetric.weightedLength_congr (Q := fun σ => (M.pt ∘ P) (u + σ * (v - u)))
      (fun σ hσ => by simp only [Function.comp_apply]; rw [hext hσ]; rfl),
      HigherDimLQGMetric.weightedLength_affine huv]
    calc HigherDimLQGMetric.weightedLength (w ∘ M.val) (M.pt ∘ P) u v
        ≤ HigherDimLQGMetric.weightedLength (w' ∘ M.val) (M.pt ∘ P) u v :=
          HigherDimLQGMetric.weightedLength_mono_weight fun τ hτ => hww' τ hτ
      _ ≤ ENNReal.ofReal Λ := hlen
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hA
  have hc0 : code 0 = P u := by rw [hcode]; simp
  have hc1 : code 1 = P v := by rw [hcode]; simp
  exact s18_admissible_code D E w B W A s code hDfin hEfin hbudget (hc0 ▸ hend0) (hc1 ▸ hend1)

open Classical in
/-- **The C7 survivor label core** (QAUDIT-9 §J2 + §K′1; see the module docstring for the diff
against `S18SurvivorLabelCoreRWSPd`). -/
structure S18SurvivorLabelCoreRWSPdC6 (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
hgw : 2 * gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, 2 * gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hyfar : ∀ i ∈ S0, max (2 * gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i)
hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
τ₀ : α → ℝ
hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R)
    x y h) (τ₀ i) - z i) < rad i / 2
hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i)
-- C7 (§K′1): the outer charged shell `[8·rad, 16·rad]` (`= [4r, 8r]` at `rad = r/2`)
mO : α → ℝ
hlowO : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (8 * rad i) (mO i)
aI : α → ℝ
haI : ∀ i ∈ S0, 0 ≤ aI i
elig : α → Set (Space p.d × Space p.d)
hinsE : ∀ i ∈ S0, ∀ u v : Space p.d, (u, v) ∈ elig i →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (u, v) < ENNReal.ofReal (aI i / 2)
heligD : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) → ∀ σ, 0 ≤ σ → σ < τ →
    2 * gm * rad i ≤ cubicalRadius (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h σ - z i) →
    (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h s ∉ s18CBall (z i) (gm * rad i)) →
    (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h (s18pdLastVisit (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) (s18CBall (z i) (gm * rad i)))) ∈ elig i
a : ℝ
S : ℝ
hq : 0 < q
hS : 0 < S
ha : 0 < a
hmcharge : ∀ i ∈ S0, aI i ≤ m i
hmLB : ∀ i ∈ S0, a * q * S ≤ m i
hmOLB : ∀ i ∈ S0, a * q * S ≤ mO i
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
-- C7 (§J2, O12-Span): `W₀` removed; S17's weight is at most the label's own discount weight
hwSle : ∀ i ∈ S0, ∀ w, wS i w ≤ Real.exp (-p.ξ.1 * f i w)
Λw : α → ℝ
hspanS : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i) →
    (Dr h).toExtMetric.weightedLen (fun v => Real.exp (-p.ξ.1 * Fof Z v))
      (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) τ₁ τ₂ ≤ ENNReal.ofReal (Λw i)
hAΛ : ∀ i ∈ S0, Λw i ≤ A i
hpath : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ P : C(unitInterval, Space p.d),
    (h, P) ∈ S17.localAdmissibleCodes Dr Er (wS i) (B i) (W i) (A i) →
    (h, P) ∈ S17.localPathObligation Dr Er (wS i) (U i) (thr Z i) c1 (f i) (buffers i)
      (ENNReal.ofReal (2 * inactive * q * S)) (ENNReal.ofReal (2 * Arest * q * S))

open Classical in
/-- The discount weight `e^{−ξ F_Z}` is bounded below by `e^{−ξ |Z| fb}` (the core's `hfb`). -/
theorem S18SurvivorLabelCoreRWSPdC6.discount_lower {p : Parameters} {Dr Er : Rule p} {α : Type*}
    [DecidableEq α] {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWSPdC6 p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (Z : Finset α) (w : Space p.d) :
    Real.exp (-p.ξ.1 * ((Z.card : ℝ) * L.fb)) ≤ Real.exp (-p.ξ.1 * Fof Z w) := by
  refine Real.exp_le_exp.mpr ?_
  have hF : Fof Z w ≤ (Z.card : ℝ) * L.fb := by
    rw [L.hFof Z w]
    calc ∑ i ∈ Z, f i w ≤ ∑ _i ∈ Z, L.fb :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (L.hfb i w)
      _ = (Z.card : ℝ) * L.fb := by rw [Finset.sum_const, nsmul_eq_mul]
  have hξ : 0 < p.ξ.1 := p.ξ.2
  nlinarith

open Classical in
/-- **S17's weight is below the discount weight along a window** (non-interleaving): between two
visits `u ≤ τ ≤ v` of `closure (W i)` the path meets no other `closure (W j)`, `j ∈ Z`, so every other
profile is `≤ 0` there (`hposW`), `F_Z ≤ f_i`, and `wS i ≤ e^{−ξ f_i} ≤ e^{−ξ F_Z}`. -/
theorem S18SurvivorLabelCoreRWSPdC6.wS_le_discount {p : Parameters} {Dr Er : Rule p} {α : Type*}
    [DecidableEq α] {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWSPdC6 p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    {Z : Finset α} (hZ : S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z)
    (hvis : ∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t))
    {i : α} (hi : i ∈ Z) {u v τ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huτ : u ≤ τ) (hτv : τ ≤ v)
    (hu' : IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) u ∈ closure (L.W i))
    (hv' : IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) v ∈ closure (L.W i)) :
    L.wS i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ) ≤
      Real.exp (-p.ξ.1 * Fof Z (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ)) := by
  set w := IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ with hw
  have hother : ∀ j ∈ Z.erase i, f j w ≤ 0 := by
    intro j hj
    obtain ⟨hji, hjZ⟩ := Finset.mem_erase.mp hj
    by_contra hpos
    push Not at hpos
    have hWj : w ∈ L.W j := L.hposW j (hZ.1 hjZ) w hpos
    exact L.hinter Z hZ hvis i hi j hjZ (Ne.symm hji) u τ v hu hv huτ hτv hu' (subset_closure hWj) hv'
  have hFle : Fof Z w ≤ f i w := by
    rw [L.hFof Z w, ← Finset.add_sum_erase Z _ hi]
    have := Finset.sum_nonpos hother
    linarith
  have hξ : 0 < p.ξ.1 := p.ξ.2
  calc L.wS i w ≤ Real.exp (-p.ξ.1 * f i w) := L.hwSle i (hZ.1 hi) w
    _ ≤ Real.exp (-p.ξ.1 * Fof Z w) := Real.exp_le_exp.mpr (by nlinarith)

open Classical in
/-- **The C7 core gives the far-gap chain's core** (`S18SurvivorLabelCoreRWPdF`): far-gap `heligD`
composed with `hinsE` is the far-gap `hinsΓ`; `hobl` from S17's path clause on windows made
admissible by the **discounted** span (`c7c_admissible_windowCodeW`). -/
def S18SurvivorLabelCoreRWSPdC6.toRWF {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWSPdC6 p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hcomp : ∀ a a', (Er h).toExtMetric (a, a') ≤ ENNReal.ofReal C' * (Dr h).toExtMetric (a, a')) :
    S18SurvivorLabelCoreRWPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ' where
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
    hgw := le_trans (by linarith [L.hgm]) L.hgw
    hgw2 := L.hgw
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := fun i hi => lt_of_le_of_lt (by nlinarith [L.hrad i hi, L.hgm]) (L.hxfar i hi)
    hxfar2 := L.hxfar
    hyfar := fun i hi => lt_of_le_of_lt (max_le_max (by nlinarith [L.hrad i hi, L.hgm]) le_rfl)
      (L.hyfar i hi)
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := fun i hi τ hτ hΓ σ hσ0 hστ hfar hgap =>
      L.hinsE i hi _ _ (L.heligD i hi τ hτ hΓ σ hσ0 hστ hfar hgap)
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
        (c7c_admissible_windowCodeW Dr Er (L.wS i) (fun w => Real.exp (-p.ξ.1 * Fof Z w)) (L.B i)
          (L.W i) (L.A i) h (s18BasePath Sel (Fof Z) h) hcomp hu huv.le hv
          (Real.exp_pos (-p.ξ.1 * ((Z.card : ℝ) * L.fb)))
          (L.hspanS Z hZ hvis i hi u v ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le hu'.1 hv'.1)
          (fun τ hτ => L.wS_le_discount hZ hvis hi ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ hτ.1
            hτ.2 hu'.1 hv'.1)
          (fun τ _ => L.discount_lower Z _)
          (L.hAΛ i (hZ.1 hi)) hu'.2 hv'.2)


/-! ## C7's instantiation (`rad = r/2`, `gm = 4`, `wm = 2·K.wm`) -/

/-- At C7's shapes the core's scales are the paper's radial order (QAUDIT-9 §K0): `gm·rad = 2r`
(contacts on the collector level), `2·gm·rad = 4r` (far-gap starts and path ends), `8·rad = 4r`
(outer charged shell `[4r, 8r]`), `rad = r/2` (inner charged shell `[r/2, r]`), and the core's
`hgm`, `hgw` hold (`8 ≤ 2·K.wm`). -/
theorem c7core_instance_ok (K : T18C7Consts) (r : ℝ) :
    (4 : ℝ) * (r / 2) = 2 * r ∧ 2 * 4 * (r / 2) = 4 * r ∧ 8 * (r / 2) = 4 * r ∧
      (2 : ℝ) ≤ 4 ∧ 2 * (4 : ℝ) ≤ 2 * K.wm := by
  have := K.wm_ge
  refine ⟨by ring, by ring, by ring, by norm_num, by linarith⟩

end PositiveQMetric

#print axioms PositiveQMetric.c7c_admissible_windowCodeW
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWSPdC6.wS_le_discount
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWSPdC6.toRWF
#print axioms PositiveQMetric.c7core_instance_ok
