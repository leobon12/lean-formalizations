import PositiveQMetric.S19.B_15
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-!
# SV-19.14: the canonical anchored all-arm excess (Lemma 13.36, first paragraph)

Lemma 13.36, paper pp. 87–88, text lines 4636–4641 and 4650–4656:
"Anchor the canonical all-arm core to a fixed rational point by joining that
point to a second rational point across the local shell, applying (13.1) to
the arbitrary arm and a crossing portion of this reference path, and returning
along the reference path. The resulting anchor cost is at most
`ϵ len_D(A) + s_ρ Z_ϵ`. A small fixed `2p` moment follows from the
deterministic-point positive moment and the all-moment core bound."
"For example the least all-arm excess is the supremum over finite Lipschitz
crossing arms of the positive part of their internal connection cost minus the
charged arm lengths."

The excess is defined intrinsically (`anchoredExcess`), as the blueprint asks,
rather than as an auxiliary core variable. All costs use `E` only. The three
results are: the anchored bound with an actual contact and an actual path
(`anchored_bound`), domination by the (13.1) core plus the reference cost
(`anchoredExcess_le`), and the moment bound of a fixed order independent of
the arm coefficient (`anchoredExcess_moment`). Its completed measurability is
the A.8 step `iSup_codes_nullMeasurable` of SV-19.15.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S19

variable {X : Type*}

theorem pairInternal_triangle (E : ExtMetric X) (U : Set X) (x y z : X) :
    pairInternal E U x z ≤ pairInternal E U x y + pairInternal E U y z := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · by_cases hz : z ∈ U
      · simp only [pairInternal, hx, hy, hz, and_self, dite_true]
        exact E.internal_triangle U ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
      · simp [pairInternal, hz]
    · simp [pairInternal, hy]
  · simp [pairInternal, hx]

theorem pairInternal_le_len (E : ExtMetric X) {U : Set X} {γ : ℝ → X} {c₀ c₁ : ℝ}
    (hγ : E.IsCurve γ c₀ c₁) (hU : MapsTo γ (Icc c₀ c₁) U) :
    pairInternal E U (γ c₀) (γ c₁) ≤ E.len γ c₀ c₁ := by
  have h0 := hU (left_mem_Icc.mpr hγ.1)
  have h1 := hU (right_mem_Icc.mpr hγ.1)
  simp only [pairInternal, h0, h1, and_self, dite_true]
  exact E.internal_le_len U hγ hU

/-- `I_E(U; image A, {u})`. -/
def curvePointInternal (E : ExtMetric X) (U : Set X) (A : ℝ → X) (a b : ℝ) (u : X) :
    ℝ≥0∞ :=
  ⨅ t ∈ Icc a b, pairInternal E U (A t) u

/-- **SV-19.14, the intrinsic excess**: the supremum over all finite
`E`-rectifiable arms crossing the patch annulus of the positive part of
`[I_E(buffer; image A, {u}) − θ len_E(A)] / s_local` (truncated subtraction in
`ℝ≥0∞` is the positive part). -/
def anchoredExcess (E : ExtMetric X) (U : Set X) (Arms : (ℝ → X) → ℝ → ℝ → Prop)
    (u : X) (θ : ℝ) (sl : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (A : ℝ → X) (a : ℝ) (b : ℝ) (_ : Arms A a b) (_ : E.IsCurve A a b)
    (_ : E.len A a b < ∞),
    (curvePointInternal E U A a b u - ENNReal.ofReal θ * E.len A a b) / sl

theorem curvePointInternal_le_excess (E : ExtMetric X) (U : Set X)
    (Arms : (ℝ → X) → ℝ → ℝ → Prop) (u : X) (θ : ℝ) {sl : ℝ≥0∞} (hsl0 : sl ≠ 0)
    (hslt : sl ≠ ∞) {A : ℝ → X} {a b : ℝ} (hA : Arms A a b) (hc : E.IsCurve A a b)
    (hlen : E.len A a b < ∞) :
    curvePointInternal E U A a b u ≤
      ENNReal.ofReal θ * E.len A a b + sl * anchoredExcess E U Arms u θ sl := by
  have h1 : (curvePointInternal E U A a b u - ENNReal.ofReal θ * E.len A a b) / sl ≤
      anchoredExcess E U Arms u θ sl :=
    le_iSup_of_le A <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hA <|
      le_iSup_of_le hc <| le_iSup_of_le hlen le_rfl
  have h2 := (ENNReal.div_le_iff hsl0 hslt).mp h1
  exact tsub_le_iff_left.mp (h2.trans_eq (mul_comm _ _))

/-- **SV-19.14, anchored bound.** On a finite excess, every finite
`E`-rectifiable crossing arm has an actual contact joined to the anchor by an
actual path inside the patch buffer, of cost `≤ θ len_E(A) + s_local (M_θ + 1)`.
The added local unit is the strict reserve that makes the path actual. -/
theorem anchored_bound (E : ExtMetric X) (U : Set X) (Arms : (ℝ → X) → ℝ → ℝ → Prop)
    (u : X) (θ : ℝ) {sl : ℝ≥0∞} (hsl0 : sl ≠ 0) (hslt : sl ≠ ∞)
    (hM : anchoredExcess E U Arms u θ sl < ∞) {A : ℝ → X} {a b : ℝ} (hA : Arms A a b)
    (hc : E.IsCurve A a b) (hlen : E.len A a b < ∞) :
    ∃ t ∈ Icc a b, ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ ∧ γ c₀ = A t ∧
      γ c₁ = u ∧ MapsTo γ (Icc c₀ c₁) U ∧
      E.len γ c₀ c₁ ≤ ENNReal.ofReal θ * E.len A a b +
        sl * (anchoredExcess E U Arms u θ sl + 1) := by
  set M := anchoredExcess E U Arms u θ sl
  have h3 := curvePointInternal_le_excess E U Arms u θ hsl0 hslt hA hc hlen
  have hfin : ENNReal.ofReal θ * E.len A a b + sl * M ≠ ∞ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlen,
      ENNReal.mul_lt_top hslt.lt_top hM⟩).ne
  have h4 : curvePointInternal E U A a b u <
      ENNReal.ofReal θ * E.len A a b + sl * (M + 1) := by
    refine h3.trans_lt ?_
    rw [mul_add, mul_one, ← add_assoc]
    exact ENNReal.lt_add_right hfin hsl0
  unfold curvePointInternal at h4
  simp only [iInf_lt_iff, exists_prop] at h4
  obtain ⟨t, ht, hlt⟩ := h4
  have hmem : A t ∈ U ∧ u ∈ U := by
    by_contra hn
    simp [pairInternal, hn] at hlt
  have heq : pairInternal E U (A t) u = E.internal U (⟨A t, hmem.1⟩, ⟨u, hmem.2⟩) := by
    simp only [pairInternal, hmem.1, hmem.2, and_self, dite_true]
  rw [heq] at hlt
  obtain ⟨γ, c₀, c₁, hγ, h0, h1, hmU, hγlen⟩ := exists_path_of_internal_lt E hlt
  exact ⟨t, ht, γ, c₀, c₁, hγ, h0, h1, hmU, hγlen⟩

/-- **SV-19.14, domination.** If (13.1) holds on the patch with core `Y`
(arm coefficient `θ`), and a reference path `R` from the anchor inside the
buffer contains a crossing portion of the patch annulus and costs at most
`s_local (Z + 1)` (a deterministic-point internal distance `s_local Z` plus one
unit of slack), then the intrinsic excess is at most `Y + (1+θ)(Z+1)`. -/
theorem anchoredExcess_le (E : ExtMetric X) (U : Set X) (Arms : (ℝ → X) → ℝ → ℝ → Prop)
    (u : X) {θ : ℝ} {sl : ℝ≥0∞} (hsl0 : sl ≠ 0) (hslt : sl ≠ ∞)
    {Y Z : ℝ≥0∞}
    (h131 : ∀ (A₁ : ℝ → X) (a₁ b₁ : ℝ) (A₂ : ℝ → X) (a₂ b₂ : ℝ), Arms A₁ a₁ b₁ →
      Arms A₂ a₂ b₂ → E.IsCurve A₁ a₁ b₁ → E.IsCurve A₂ a₂ b₂ → E.len A₁ a₁ b₁ < ∞ →
      E.len A₂ a₂ b₂ < ∞ →
      curvesInternal E U A₁ a₁ b₁ A₂ a₂ b₂ ≤
        ENNReal.ofReal θ * (E.len A₁ a₁ b₁ + E.len A₂ a₂ b₂) + sl * Y)
    (R : ℝ → X) {r₀ r₁ r₀' r₁' : ℝ} (hR : E.IsCurve R r₀ r₁) (hRu : R r₀ = u)
    (hRU : MapsTo R (Icc r₀ r₁) U) (h₀ : r₀ ≤ r₀') (h₀₁ : r₀' ≤ r₁') (h₁ : r₁' ≤ r₁)
    (hRarm : Arms R r₀' r₁') (hRlen : E.len R r₀ r₁ ≤ sl * (Z + 1)) :
    anchoredExcess E U Arms u θ sl ≤ Y + (1 + ENNReal.ofReal θ) * (Z + 1) := by
  by_cases hZ : Z = ∞
  · simp [hZ]
  have hLR : E.len R r₀ r₁ < ∞ :=
    hRlen.trans_lt (ENNReal.mul_lt_top hslt.lt_top
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hZ, ENNReal.one_lt_top⟩))
  have hR' : E.IsCurve R r₀' r₁' := ⟨h₀₁, hR.2.mono (Icc_subset_Icc h₀ h₁)⟩
  have hLR' : E.len R r₀' r₁' ≤ E.len R r₀ r₁ := by
    calc E.len R r₀' r₁' ≤ E.len R r₀ r₀' + E.len R r₀' r₁' + E.len R r₁' r₁ :=
          le_add_self.trans le_self_add
      _ = E.len R r₀ r₁ := by rw [E.len_add R h₀ h₀₁, E.len_add R (h₀.trans h₀₁) h₁]
  refine iSup_le fun A => iSup_le fun a => iSup_le fun b => iSup_le fun hA =>
    iSup_le fun hc => iSup_le fun hlen => ?_
  rw [ENNReal.div_le_iff hsl0 hslt, tsub_le_iff_left]
  set c := curvesInternal E U A a b R r₀' r₁'
  have hc131 := h131 A a b R r₀' r₁' hA hRarm hc hR' hlen (hLR'.trans_lt hLR)
  -- returning along the reference path
  have hback : ∀ t ∈ Icc r₀' r₁', pairInternal E U (R t) u ≤ E.len R r₀ r₁ := by
    intro t ht
    have hct : E.IsCurve R r₀ t := ⟨h₀.trans ht.1, hR.2.mono (Icc_subset_Icc le_rfl
      (ht.2.trans h₁))⟩
    have hU' : MapsTo R (Icc r₀ t) U := hRU.mono_left (Icc_subset_Icc le_rfl (ht.2.trans h₁))
    rw [pairInternal_comm, ← hRu]
    refine (pairInternal_le_len E hct hU').trans ?_
    calc E.len R r₀ t ≤ E.len R r₀ t + E.len R t r₁ := le_self_add
      _ = E.len R r₀ r₁ := E.len_add R (h₀.trans ht.1) (ht.2.trans h₁)
  have hcp : curvePointInternal E U A a b u ≤ c + E.len R r₀ r₁ := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη hfin => ?_
    have hlt : c < c + η := ENNReal.lt_add_right (by
      have : c ≤ c + E.len R r₀ r₁ := le_self_add
      exact (this.trans_lt hfin).ne) (by simpa using hη.ne')
    unfold c curvesInternal at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨t₁, ht₁, t₂, ht₂, hlt⟩ := hlt
    calc curvePointInternal E U A a b u ≤ pairInternal E U (A t₁) u :=
          iInf₂_le t₁ ht₁
      _ ≤ pairInternal E U (A t₁) (R t₂) + pairInternal E U (R t₂) u :=
          pairInternal_triangle E U _ _ _
      _ ≤ (c + η) + E.len R r₀ r₁ := add_le_add hlt.le (hback t₂ ht₂)
      _ = c + E.len R r₀ r₁ + η := by ring
  calc curvePointInternal E U A a b u ≤ c + E.len R r₀ r₁ := hcp
    _ ≤ (ENNReal.ofReal θ * (E.len A a b + E.len R r₀' r₁') + sl * Y) + E.len R r₀ r₁ :=
        add_le_add hc131 le_rfl
    _ ≤ (ENNReal.ofReal θ * (E.len A a b + E.len R r₀ r₁) + sl * Y) + E.len R r₀ r₁ := by
        gcongr
    _ = ENNReal.ofReal θ * E.len A a b + (sl * Y + (1 + ENNReal.ofReal θ) * E.len R r₀ r₁) := by
        ring
    _ ≤ ENNReal.ofReal θ * E.len A a b + (sl * Y + (1 + ENNReal.ofReal θ) * (sl * (Z + 1))) := by
        gcongr
    _ = ENNReal.ofReal θ * E.len A a b + (Y + (1 + ENNReal.ofReal θ) * (Z + 1)) * sl := by
        ring

/-- A lower positive moment is uniformly bounded by one plus a given positive
moment. -/
theorem lower_moment_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0∞)
    {r m : ℝ} (hr : 0 ≤ r) (hrm : r ≤ m)
    {K : ℝ≥0∞} (hK : (∫⁻ ω, F ω ^ m ∂μ) ≤ K) :
    (∫⁻ ω, F ω ^ r ∂μ) ≤ 1 + K := by
  calc
    _ ≤ ∫⁻ ω, 1 + F ω ^ m ∂μ := lintegral_mono fun ω => by
      by_cases h : F ω ≤ 1
      · exact (ENNReal.rpow_le_one h hr).trans (le_add_right le_rfl)
      · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hrm).trans
          (le_add_left le_rfl)
    _ = 1 + ∫⁻ ω, F ω ^ m ∂μ := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := by gcongr

/-- **SV-19.14, moments.** With a deterministic-point moment of order `q₀ > 0`
for the reference cost and moments of order `m = min q₀ 1` for the core
(the core has all moments), the excess has a moment of the fixed order `m`,
which does not depend on `θ`; only the bound does. -/
theorem anchoredExcess_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M Y Z : Ω → ℝ≥0∞) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) {θ m q₀ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hmq : m ≤ q₀)
    {KY KZ : ℝ≥0∞} (hKY : (∫⁻ ω, Y ω ^ m ∂P) ≤ KY) (hKZ : (∫⁻ ω, Z ω ^ q₀ ∂P) ≤ KZ)
    (hdom : ∀ᵐ ω ∂P, M ω ≤ Y ω + (1 + ENNReal.ofReal θ) * (Z ω + 1)) :
    (∫⁻ ω, M ω ^ m ∂P) ≤ KY + (1 + ENNReal.ofReal θ) ^ m * ((1 + KZ) + 1) := by
  set c := 1 + ENNReal.ofReal θ
  have hpt : ∀ᵐ ω ∂P, M ω ^ m ≤ Y ω ^ m + c ^ m * (Z ω ^ m + 1) := by
    filter_upwards [hdom] with ω hω
    calc M ω ^ m ≤ (Y ω + c * (Z ω + 1)) ^ m := ENNReal.rpow_le_rpow hω hm.le
      _ ≤ Y ω ^ m + (c * (Z ω + 1)) ^ m := ENNReal.rpow_add_le_add_rpow _ _ hm.le hm1
      _ = Y ω ^ m + c ^ m * (Z ω + 1) ^ m := by rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
      _ ≤ Y ω ^ m + c ^ m * (Z ω ^ m + 1 ^ m) := by
          gcongr; exact ENNReal.rpow_add_le_add_rpow _ _ hm.le hm1
      _ = Y ω ^ m + c ^ m * (Z ω ^ m + 1) := by rw [ENNReal.one_rpow]
  calc (∫⁻ ω, M ω ^ m ∂P) ≤ ∫⁻ ω, Y ω ^ m + c ^ m * (Z ω ^ m + 1) ∂P := lintegral_mono_ae hpt
    _ = (∫⁻ ω, Y ω ^ m ∂P) + c ^ m * ((∫⁻ ω, Z ω ^ m ∂P) + 1) := by
        rw [lintegral_add_left' (hY.pow_const m)]
        congr 1
        rw [lintegral_const_mul'' (f := fun ω => Z ω ^ m + 1) _
          ((hZ.pow_const m).add aemeasurable_const), lintegral_add_left' (hZ.pow_const m)]
        simp
    _ ≤ KY + c ^ m * ((1 + KZ) + 1) := by
        gcongr
        exact lower_moment_bound P Z hm.le hmq hKZ

/-- A variable with a finite positive moment is almost surely finite. -/
theorem ae_lt_top_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞} (hK : K < ∞)
    (hm : (∫⁻ ω, F ω ^ q ∂P) ≤ K) : ∀ᵐ ω ∂P, F ω < ∞ := by
  filter_upwards [ae_lt_top' (hF.pow_const q) (hm.trans_lt hK).ne] with ω hω
  by_contra hbad
  rw [top_unique (not_lt.mp hbad), ENNReal.top_rpow_of_pos hq] at hω
  exact lt_irrefl _ hω

/-- **SV-19.14 over a countable family of patches.** Inputs, per patch `π`
(buffer `U π`, crossing arms `Arms π`, anchor `u π`, opposite reference point
`u' π`, local unit `sl π`): (13.1) with core `Y π θ` for every arm coefficient
`θ > 0` (U4 / SV-13.2), all core moments uniformly in the patch, a fixed
positive moment `q₀` of the normalized deterministic-point distance
`Z = I_E(U; u, u') / s_local`, uniformly (U4, item 3), and the deterministic
geometry that every path from `u` to `u'` inside the buffer contains a crossing
portion of the patch annulus (SV-19.13). Conclusions: one moment order
`m ∈ (0,1]` chosen before `θ`; for each `θ` a uniform bound on the `m`-th
moment of the intrinsic excess; and, almost surely, a finite excess and the
anchored bound for every arm. -/
theorem patch_excess {Ω Pch : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Ω → ExtMetric X) (U : Pch → Set X)
    (Arms : Pch → (ℝ → X) → ℝ → ℝ → Prop) (u u' : Pch → X) (sl : Pch → Ω → ℝ≥0∞)
    (hsl : ∀ k ω, sl k ω ≠ 0 ∧ sl k ω ≠ ∞) (Y : Pch → ℝ → Ω → ℝ≥0∞)
    (h131 : ∀ θ : ℝ, 0 < θ → ∀ k, ∀ᵐ ω ∂P, ∀ (A₁ : ℝ → X) (a₁ b₁ : ℝ) (A₂ : ℝ → X)
      (a₂ b₂ : ℝ), Arms k A₁ a₁ b₁ → Arms k A₂ a₂ b₂ → (E ω).IsCurve A₁ a₁ b₁ →
      (E ω).IsCurve A₂ a₂ b₂ → (E ω).len A₁ a₁ b₁ < ∞ → (E ω).len A₂ a₂ b₂ < ∞ →
      curvesInternal (E ω) (U k) A₁ a₁ b₁ A₂ a₂ b₂ ≤
        ENNReal.ofReal θ * ((E ω).len A₁ a₁ b₁ + (E ω).len A₂ a₂ b₂) + sl k ω * Y k θ ω)
    (hY : ∀ θ : ℝ, 0 < θ → ∀ q : ℝ, 0 < q → ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ k,
      AEMeasurable (Y k θ) P ∧ (∫⁻ ω, Y k θ ω ^ q ∂P) ≤ K)
    (hZ : ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ k,
      AEMeasurable (fun ω => pairInternal (E ω) (U k) (u k) (u' k) / sl k ω) P ∧
      (∫⁻ ω, (pairInternal (E ω) (U k) (u k) (u' k) / sl k ω) ^ q₀ ∂P) ≤ K)
    (hgeo : ∀ k ω (γ : ℝ → X) (c₀ c₁ : ℝ), (E ω).IsCurve γ c₀ c₁ → γ c₀ = u k →
      γ c₁ = u' k → MapsTo γ (Icc c₀ c₁) (U k) →
      ∃ c₀' c₁' : ℝ, c₀ ≤ c₀' ∧ c₀' ≤ c₁' ∧ c₁' ≤ c₁ ∧ Arms k γ c₀' c₁') :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ θ : ℝ, 0 < θ → ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ k,
      (∫⁻ ω, anchoredExcess (E ω) (U k) (Arms k) (u k) θ (sl k ω) ^ m ∂P) ≤ K ∧
      (∀ᵐ ω ∂P, anchoredExcess (E ω) (U k) (Arms k) (u k) θ (sl k ω) ≤
        Y k θ ω + (1 + ENNReal.ofReal θ) *
          (pairInternal (E ω) (U k) (u k) (u' k) / sl k ω + 1)) ∧
      ∀ᵐ ω ∂P, anchoredExcess (E ω) (U k) (Arms k) (u k) θ (sl k ω) < ∞ ∧
        ∀ (A : ℝ → X) (a b : ℝ), Arms k A a b → (E ω).IsCurve A a b →
          (E ω).len A a b < ∞ →
          ∃ t ∈ Icc a b, ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), (E ω).IsCurve γ c₀ c₁ ∧
            γ c₀ = A t ∧ γ c₁ = u k ∧ MapsTo γ (Icc c₀ c₁) (U k) ∧
            (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal θ * (E ω).len A a b +
              sl k ω * (anchoredExcess (E ω) (U k) (Arms k) (u k) θ (sl k ω) + 1) := by
  obtain ⟨q₀, hq₀, KZ, hKZ, hZk⟩ := hZ
  refine ⟨min q₀ 1, lt_min hq₀ one_pos, min_le_right _ _, fun θ hθ => ?_⟩
  set m := min q₀ 1
  have hm : 0 < m := lt_min hq₀ one_pos
  obtain ⟨KY, hKY, hYk⟩ := hY θ hθ m hm
  -- domination, almost surely, patch by patch
  have hdom : ∀ k, ∀ᵐ ω ∂P, anchoredExcess (E ω) (U k) (Arms k) (u k) θ (sl k ω) ≤
      Y k θ ω + (1 + ENNReal.ofReal θ) *
        (pairInternal (E ω) (U k) (u k) (u' k) / sl k ω + 1) := by
    intro k
    filter_upwards [h131 θ hθ k] with ω h131ω
    set Z := pairInternal (E ω) (U k) (u k) (u' k) / sl k ω
    by_cases hZtop : Z = ∞
    · simp [hZtop]
    have hI : pairInternal (E ω) (U k) (u k) (u' k) < ∞ := by
      have h := ENNReal.mul_lt_top (hsl k ω).2.lt_top (lt_top_iff_ne_top.mpr hZtop)
      rwa [ENNReal.mul_div_cancel (hsl k ω).1 (hsl k ω).2] at h
    have hmem : u k ∈ U k ∧ u' k ∈ U k := by
      by_contra hn
      simp [pairInternal, hn] at hI
    have heq : pairInternal (E ω) (U k) (u k) (u' k) =
        (E ω).internal (U k) (⟨u k, hmem.1⟩, ⟨u' k, hmem.2⟩) := by
      simp only [pairInternal, hmem.1, hmem.2, and_self, dite_true]
    have hlt : (E ω).internal (U k) (⟨u k, hmem.1⟩, ⟨u' k, hmem.2⟩) < sl k ω * (Z + 1) := by
      rw [mul_add, mul_one, ENNReal.mul_div_cancel (hsl k ω).1 (hsl k ω).2, ← heq]
      exact ENNReal.lt_add_right hI.ne (hsl k ω).1
    obtain ⟨R, r₀, r₁, hR, hR0, hR1, hRU, hRlen⟩ := exists_path_of_internal_lt (E ω) hlt
    obtain ⟨r₀', r₁', h₀, h₀₁, h₁, harm⟩ := hgeo k ω R r₀ r₁ hR hR0 hR1 hRU
    exact anchoredExcess_le (E ω) (U k) (Arms k) (u k) (hsl k ω).1 (hsl k ω).2 h131ω R hR
      hR0 hRU h₀ h₀₁ h₁ harm hRlen
  refine ⟨KY + (1 + ENNReal.ofReal θ) ^ m * ((1 + KZ) + 1), ?_, fun k => ?_⟩
  · have : (1 + ENNReal.ofReal θ) ^ m < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hm.le (by simp)
    exact ENNReal.add_lt_top.mpr ⟨hKY, ENNReal.mul_lt_top this (by finiteness)⟩
  obtain ⟨hYm, hYb⟩ := hYk k
  obtain ⟨hZm, hZb⟩ := hZk k
  refine ⟨anchoredExcess_moment P _ _ _ hYm hZm hm (min_le_right _ _) (min_le_left _ _)
    hYb hZb (hdom k), hdom k, ?_⟩
  filter_upwards [hdom k, ae_lt_top_of_moment hYm hm hKY hYb,
    ae_lt_top_of_moment hZm hq₀ hKZ hZb] with ω hd hYf hZf
  have hMfin : anchoredExcess (E ω) (U k) (Arms k) (u k) θ (sl k ω) < ∞ :=
    hd.trans_lt (ENNReal.add_lt_top.mpr ⟨hYf, ENNReal.mul_lt_top (by simp)
      (ENNReal.add_lt_top.mpr ⟨hZf, ENNReal.one_lt_top⟩)⟩)
  exact ⟨hMfin, fun A a b hA hc hlen =>
    anchored_bound (E ω) (U k) (Arms k) (u k) θ (hsl k ω).1 (hsl k ω).2 hMfin hA hc hlen⟩

end PositiveQMetric.S19

#print axioms PositiveQMetric.S19.anchored_bound
#print axioms PositiveQMetric.S19.anchoredExcess_le
#print axioms PositiveQMetric.S19.anchoredExcess_moment
#print axioms PositiveQMetric.S19.patch_excess
