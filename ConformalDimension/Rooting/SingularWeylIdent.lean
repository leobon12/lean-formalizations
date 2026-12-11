import ConformalDimension.Rooting.SingularWeyl

/-!
# Identification of a singular Weyl scaling (packet PC4b, item 1)

`IsLocalWeylModel ξ φ x M D₁`: away from the point `x`, the continuous metric `D₁` is locally a Weyl scaling of `M`:
every `y ≠ x` has an open neighbourhood `U ∌ x` and a continuous `ψ = φ` on `U` such that `D₁(·,·;U) = E(·,·;U)` for a
continuous metric `E` with `E = e^{ξ ψ}·M`.

**Main theorem** (`IsLocalWeylModel.ofReal_eq_singWeylScale`): if moreover `D₁` is a length metric and `ξ φ` is bounded
below near `x`, then `D₁ = e^{ξ φ}·M` (`singWeylScale`, the singular Weyl scaling, weight `∞` at `x`). Consequently
the singular Weyl scaling is a continuous metric inducing the Euclidean topology, a length metric, proper when `D₁` is,
and its internal metric on every open `U ∌ x` is that of the ordinary Weyl scaling by any continuous `ψ = φ` on `U`
(`IsLocalWeylModel.internal_eq`).

No decay hypothesis is needed: continuity at `x` comes from `D₁` (a `ContMetric`); the singular weight only enters
through paths that meet `x` at their endpoints (first and last hitting times).

Steps: (1) `curveLength_eq_lintegral`: for an `M`-unit-speed path avoiding `x`, its `D₁`-length is its singular Weyl
cost (local identity by HigherDimLQGMetric's Lemma 2.1(c) + `le_of_local_le`); (2) the same with `x` allowed at the
endpoints (`…_of_Ioo`); (3) `M`-lengths of `D₁`-rectifiable paths near `x` are finite (`ofReal_exp_mul_curveLength_le`);
(4) reparametrizing a `D₁`-near-geodesic by `M`-arclength (`singWeylScale_le_curveLength`); (5) the identification.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Local Weyl model away from `x`**: every `y ≠ x` has an open neighbourhood `U ∌ x` and a continuous weight `ψ`
equal to `φ` on `U` such that `D₁(·,·;U) = E(·,·;U)` for a continuous metric `E = e^{ξ ψ}·M`. -/
def IsLocalWeylModel (ξ : ℝ) (φ : Rd d → ℝ) (x : Rd d) (M D₁ : ContMetric d) : Prop :=
  ∀ y, y ≠ x → ∃ (U : Set (Rd d)) (ψ : C(Rd d, ℝ)) (E : ContMetric d), IsOpen U ∧ y ∈ U ∧ x ∉ U ∧
    (∀ u ∈ U, ψ u = φ u) ∧ (∀ a b, ENNReal.ofReal (E.1 (a, b)) = weylScale ξ ψ M a b) ∧
    ∀ a ∈ U, ∀ b ∈ U, D₁.internal U a b = E.internal U a b

/-- A curve continuous on `[a, b]` stays in an open set `U ∋ P τ` on a window around `τ`. -/
theorem exists_window_mapsTo {P : ℝ → Rd d} {a b τ : ℝ} (hc : ContinuousOn P (Icc a b))
    (hτ : τ ∈ Icc a b) {U : Set (Rd d)} (hU : IsOpen U) (hPU : P τ ∈ U) :
    ∃ ε > 0, ∀ s t, a ≤ s → t ≤ b → τ - ε < s → t < τ + ε → ∀ r ∈ Icc s t, P r ∈ U := by
  have hmem : P ⁻¹' U ∈ 𝓝[Icc a b] τ := hc τ hτ (hU.mem_nhds hPU)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  refine ⟨ε, hε, fun s t has htb hs ht r hr => hsub ⟨?_, has.trans hr.1, hr.2.trans htb⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2]

/-- First and last hitting times of `x` by a continuous curve. -/
theorem exists_first_last_hit {P : ℝ → Rd d} {a b : ℝ} {x : Rd d} (hc : ContinuousOn P (Icc a b))
    (hT : ∃ t ∈ Icc a b, P t = x) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ b ∧ P t₁ = x ∧ P t₂ = x ∧ (∀ t ∈ Ico a t₁, P t ≠ x) ∧
      ∀ t ∈ Ioc t₂ b, P t ≠ x := by
  set T := Icc a b ∩ P ⁻¹' {x} with hTdef
  have hTc : IsClosed T := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨t₀, ht₀, hPt₀⟩ := hT
  have hne : T.Nonempty := ⟨t₀, ht₀, hPt₀⟩
  have hbb : BddBelow T := ⟨a, fun t ht => ht.1.1⟩
  have hba : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  have h1 := hTc.csInf_mem hne hbb
  have h2 := hTc.csSup_mem hne hba
  refine ⟨sInf T, sSup T, h1.1.1, csInf_le_csSup hne hbb hba, h2.1.2, h1.2, h2.2, ?_, ?_⟩
  · intro t ht hPt
    exact absurd (csInf_le hbb ⟨⟨ht.1, ht.2.le.trans h1.1.2⟩, hPt⟩) (not_le.2 ht.2)
  · intro t ht hPt
    exact absurd (le_csSup hba ⟨⟨h2.1.1.trans ht.1.le, ht.2⟩, hPt⟩) (not_le.2 ht.1)

variable {ξ : ℝ} {φ : Rd d → ℝ} {x : Rd d} {M D₁ : ContMetric d}

/-- On a model set `U`: the `D₁`-length of an `M`-unit-speed path in `U` is its Weyl cost. -/
theorem curveLength_eq_lintegral_of_mapsTo {U : Set (Rd d)} {ψ : C(Rd d, ℝ)} {E : ContMetric d}
    (hxU : x ∉ U) (hψ : ∀ u ∈ U, ψ u = φ u)
    (hE : ∀ a b, ENNReal.ofReal (E.1 (a, b)) = weylScale ξ ψ M a b)
    (hint : ∀ a ∈ U, ∀ b ∈ U, D₁.internal U a b = E.internal U a b) {P : ℝ → Rd d} {s t : ℝ}
    (hst : s ≤ t) (hu : HasUnitSpeedOn (M.pt ∘ P) (Icc s t)) (hc : ContinuousOn P (Icc s t))
    (hPU : ∀ r ∈ Icc s t, P r ∈ U) :
    curveLength (D₁.pt ∘ P) s t = ∫⁻ r in Icc s t, singWeight ξ φ x (P r) := by
  have hw : ContinuousOn (fun r => M.weylWeight ξ ψ ((M.pt ∘ P) r)) (Icc s t) :=
    (M.continuous_weylWeight ξ ψ).comp_continuousOn (M.continuous_pt.comp_continuousOn hc)
  calc curveLength (D₁.pt ∘ P) s t = curveLength (E.pt ∘ P) s t :=
        curveLength_eq_of_internal_eq hint hc hPU
    _ = weightedLength (M.weylWeight ξ ψ) (M.pt ∘ P) s t :=
        curveLength_eq_weightedLength_of_weyl hE hc
    _ = ∫⁻ r in Icc s t, ENNReal.ofReal (M.weylWeight ξ ψ ((M.pt ∘ P) r)) :=
        weightedLength_of_hasUnitSpeedOn hst hu hw
    _ = ∫⁻ r in Icc s t, singWeight ξ φ x (P r) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
        have hne : P r ≠ x := fun h => hxU (h ▸ hPU r hr)
        simp only [Function.comp_apply, ContMetric.weylWeight_pt, hψ _ (hPU r hr),
          singWeight_of_ne hne]

namespace IsLocalWeylModel

/-- `φ` is continuous off `x`. -/
theorem continuousAt (hloc : IsLocalWeylModel ξ φ x M D₁) {y : Rd d} (hy : y ≠ x) :
    ContinuousAt φ y := by
  obtain ⟨U, ψ, E, hU, hyU, -, hψ, -, -⟩ := hloc y hy
  have heq : (ψ : Rd d → ℝ) =ᶠ[𝓝 y] φ := Filter.eventually_of_mem (hU.mem_nhds hyU) hψ
  exact ψ.continuous.continuousAt.congr heq

theorem continuousOn (hloc : IsLocalWeylModel ξ φ x M D₁) : ContinuousOn φ {x}ᶜ :=
  fun _ hy => (hloc.continuousAt hy).continuousWithinAt

/-- **Step 1.** For an `M`-unit-speed path avoiding `x`, the `D₁`-length is the singular Weyl cost. -/
theorem curveLength_eq_lintegral (hloc : IsLocalWeylModel ξ φ x M D₁) {P : ℝ → Rd d} {a b : ℝ}
    (hab : a ≤ b) (hu : HasUnitSpeedOn (M.pt ∘ P) (Icc a b)) (hc : ContinuousOn P (Icc a b))
    (hx : ∀ t ∈ Icc a b, P t ≠ x) :
    curveLength (D₁.pt ∘ P) a b = ∫⁻ t in Icc a b, singWeight ξ φ x (P t) := by
  have hF : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b →
      curveLength (D₁.pt ∘ P) s u = curveLength (D₁.pt ∘ P) s t + curveLength (D₁.pt ∘ P) t u :=
    fun s t u _ hst htu _ => (curveLength_add _ hst htu).symm
  have hG : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b →
      ∫⁻ r in Icc s u, singWeight ξ φ x (P r) =
        (∫⁻ r in Icc s t, singWeight ξ φ x (P r)) + ∫⁻ r in Icc t u, singWeight ξ φ x (P r) :=
    fun s t u _ hst htu _ => setLIntegral_Icc_add _ hst htu
  have hloc' : ∀ τ ∈ Icc a b, ∃ ε > 0, ∀ s t, a ≤ s → s ≤ t → t ≤ b → τ - ε < s → t < τ + ε →
      curveLength (D₁.pt ∘ P) s t = ∫⁻ r in Icc s t, singWeight ξ φ x (P r) := by
    intro τ hτ
    obtain ⟨U, ψ, E, hU, hyU, hxU, hψ, hE, hint⟩ := hloc (P τ) (hx τ hτ)
    obtain ⟨ε, hε, hwin⟩ := exists_window_mapsTo hc hτ hU hyU
    refine ⟨ε, hε, fun s t has hst htb hs ht => ?_⟩
    exact curveLength_eq_lintegral_of_mapsTo hxU hψ hE hint hst (hasUnitSpeedOn_mono_Icc hu has htb)
      (hc.mono (Icc_subset_Icc has htb)) (hwin s t has htb hs ht)
  refine le_antisymm (le_of_local_le hab hF hG fun τ hτ => ?_)
    (le_of_local_le hab hG hF fun τ hτ => ?_)
  · obtain ⟨ε, hε, h⟩ := hloc' τ hτ
    exact ⟨ε, hε, fun s t h1 h2 h3 h4 h5 => (h s t h1 h2 h3 h4 h5).le⟩
  · obtain ⟨ε, hε, h⟩ := hloc' τ hτ
    exact ⟨ε, hε, fun s t h1 h2 h3 h4 h5 => (h s t h1 h2 h3 h4 h5).ge⟩

/-- **Step 2.** The same when the path may meet `x` at its endpoints. -/
theorem curveLength_eq_lintegral_of_Ioo (hloc : IsLocalWeylModel ξ φ x M D₁) {P : ℝ → Rd d}
    {a b : ℝ} (hu : HasUnitSpeedOn (M.pt ∘ P) (Icc a b))
    (hc : ContinuousOn P (Icc a b)) (hx : ∀ t ∈ Ioo a b, P t ≠ x) :
    curveLength (D₁.pt ∘ P) a b = ∫⁻ t in Icc a b, singWeight ξ φ x (P t) := by
  have hsub : ∀ s t, a < s → s ≤ t → t < b →
      curveLength (D₁.pt ∘ P) s t = ∫⁻ r in Icc s t, singWeight ξ φ x (P r) := fun s t hs hst ht =>
    hloc.curveLength_eq_lintegral hst (hasUnitSpeedOn_mono_Icc hu hs.le ht.le)
      (hc.mono (Icc_subset_Icc hs.le ht.le)) fun r hr => hx r ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  refine le_antisymm (curveLength_le_of_forall_Ioo (D₁.continuous_pt.comp_continuousOn hc)
    fun s t hs hst ht => ?_) (setLIntegral_Icc_le_of_forall_Ioo _ fun s t hs hst ht => ?_)
  · rw [hsub s t hs hst ht]
    exact lintegral_mono_set (Icc_subset_Icc hs.le ht.le)
  · rw [← hsub s t hs hst ht]
    exact curveLength_mono _ hs.le ht.le

/-- `ξ φ` is bounded below on every compact set minus `x`, if it is bounded below near `x`. -/
theorem exists_lt_of_isCompact (hloc : IsLocalWeylModel ξ φ x M D₁)
    (hbdd : ∃ c r, 0 < r ∧ ∀ y, y ≠ x → dist y x < r → c ≤ ξ * φ y) {K : Set (Rd d)}
    (hK : IsCompact K) : ∃ m, ∀ y ∈ K, y ≠ x → m < ξ * φ y := by
  obtain ⟨c, r, hr, hc⟩ := hbdd
  have hK' : IsCompact (K \ Metric.ball x r) := hK.diff Metric.isOpen_ball
  have hsub : K \ Metric.ball x r ⊆ {x}ᶜ := fun y hy hyx => by
    rw [mem_singleton_iff] at hyx
    exact hy.2 (hyx ▸ Metric.mem_ball_self hr)
  obtain ⟨m₁, hm₁⟩ := hK'.bddBelow_image (f := fun y => ξ * φ y)
    (continuousOn_const.mul (hloc.continuousOn.mono hsub))
  refine ⟨min m₁ c - 1, fun y hy hyx => ?_⟩
  by_cases hyr : dist y x < r
  · have := hc y hyx hyr
    linarith [min_le_right m₁ c]
  · have := hm₁ ⟨y, ⟨hy, fun h => hyr (by rwa [Metric.mem_ball] at h)⟩, rfl⟩
    linarith [min_le_left m₁ c]

/-- **Step 3.** Where `ξ φ > m` along a path avoiding `x`, `e^m · len(P; M) ≤ len(P; D₁)`. -/
theorem ofReal_exp_mul_curveLength_le (hloc : IsLocalWeylModel ξ φ x M D₁) {P : ℝ → Rd d}
    {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn P (Icc a b)) (hx : ∀ t ∈ Icc a b, P t ≠ x) {m : ℝ}
    (hm : ∀ t ∈ Icc a b, m < ξ * φ (P t)) :
    ENNReal.ofReal (Real.exp m) * curveLength (M.pt ∘ P) a b ≤ curveLength (D₁.pt ∘ P) a b := by
  refine le_of_local_le (F := fun s t => ENNReal.ofReal (Real.exp m) * curveLength (M.pt ∘ P) s t)
    (G := fun s t => curveLength (D₁.pt ∘ P) s t) hab
    (fun s t u _ hst htu _ => by rw [← curveLength_add _ hst htu, mul_add])
    (fun s t u _ hst htu _ => (curveLength_add _ hst htu).symm) fun τ hτ => ?_
  obtain ⟨U, ψ, E, hU, hyU, hxU, hψ, hE, hint⟩ := hloc (P τ) (hx τ hτ)
  set V := U ∩ {u | m < ξ * ψ u} with hVdef
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const (continuous_const.mul ψ.continuous))
  have hPV : P τ ∈ V := ⟨hyU, by simpa only [mem_ofPred_eq, hψ _ hyU] using hm τ hτ⟩
  obtain ⟨ε, hε, hwin⟩ := exists_window_mapsTo hc hτ hV hPV
  refine ⟨ε, hε, fun s t has hst htb hs ht => ?_⟩
  have hPst := hwin s t has htb hs ht
  have hcst : ContinuousOn P (Icc s t) := hc.mono (Icc_subset_Icc has htb)
  calc ENNReal.ofReal (Real.exp m) * curveLength (M.pt ∘ P) s t ≤ curveLength (E.pt ∘ P) s t :=
        le_curveLength_weyl E hE (M.continuous_pt.comp_continuousOn hcst) hV hPst
          fun u hu => hu.2.le
    _ = curveLength (D₁.pt ∘ P) s t :=
        (curveLength_eq_of_internal_eq hint hcst fun r hr => (hPst r hr).1).symm

/-- **Step 3′.** The same for a path that may meet `x` at its endpoints. -/
theorem ofReal_exp_mul_curveLength_le_of_Ioo (hloc : IsLocalWeylModel ξ φ x M D₁) {P : ℝ → Rd d}
    {a b : ℝ} (hc : ContinuousOn P (Icc a b)) (hx : ∀ t ∈ Ioo a b, P t ≠ x) {m : ℝ}
    (hm : ∀ t ∈ Ioo a b, m < ξ * φ (P t)) :
    ENNReal.ofReal (Real.exp m) * curveLength (M.pt ∘ P) a b ≤ curveLength (D₁.pt ∘ P) a b := by
  have he0 : ENNReal.ofReal (Real.exp m) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos m)).ne'
  have hetop : ENNReal.ofReal (Real.exp m) ≠ ∞ := ENNReal.ofReal_ne_top
  have hM : curveLength (M.pt ∘ P) a b ≤
      curveLength (D₁.pt ∘ P) a b / ENNReal.ofReal (Real.exp m) := by
    refine curveLength_le_of_forall_Ioo (M.continuous_pt.comp_continuousOn hc)
      fun s t hs hst ht => ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl hetop), mul_comm]
    exact (hloc.ofReal_exp_mul_curveLength_le hst (hc.mono (Icc_subset_Icc hs.le ht.le))
      (fun r hr => hx r ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩)
      (fun r hr => hm r ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩)).trans (curveLength_mono _ hs.le ht.le)
  calc ENNReal.ofReal (Real.exp m) * curveLength (M.pt ∘ P) a b
      ≤ ENNReal.ofReal (Real.exp m) * (curveLength (D₁.pt ∘ P) a b / ENNReal.ofReal (Real.exp m)) :=
        by gcongr
    _ = curveLength (D₁.pt ∘ P) a b := ENNReal.mul_div_cancel he0 hetop

/-- **Step 4 (reparametrization).** A path from `P a` to `P b` meeting `x` at most at its endpoints, with `ξ φ > m`
along it, bounds the singular Weyl scaling by its `D₁`-length (reparametrize it by `M`-arclength). -/
theorem singWeylScale_le_curveLength (hloc : IsLocalWeylModel ξ φ x M D₁) {P : ℝ → Rd d} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn P (Icc a b)) (hx : ∀ t ∈ Ioo a b, P t ≠ x) {m : ℝ}
    (hm : ∀ t ∈ Ioo a b, m < ξ * φ (P t)) :
    singWeylScale ξ φ x M (P a) (P b) ≤ curveLength (D₁.pt ∘ P) a b := by
  by_cases hDfin : curveLength (D₁.pt ∘ P) a b = ∞
  · rw [hDfin]; exact le_top
  have he0 : ENNReal.ofReal (Real.exp m) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos m)).ne'
  have hMfin : curveLength (M.pt ∘ P) a b ≠ ∞ := by
    have h := (hloc.ofReal_exp_mul_curveLength_le_of_Ioo hc hx hm).trans_lt (lt_top_iff_ne_top.2 hDfin)
    rcases ENNReal.mul_lt_top_iff.1 h with h' | h' | h'
    · exact h'.2.ne
    · exact absurd h' he0
    · rw [h']; exact ENNReal.zero_ne_top
  set Pm : ℝ → M.Space := M.pt ∘ P with hPm
  have hcm : ContinuousOn Pm (Icc a b) := M.continuous_pt.comp_continuousOn hc
  set ℓ : ℝ := (curveLength Pm a b).toReal with hℓ
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  set Q : ℝ → Rd d := M.unpt ∘ lengthParam Pm a b with hQ
  set σ : ℝ → ℝ := variationOnFromTo Pm (Icc a b) a with hσ
  have hu : HasUnitSpeedOn (M.pt ∘ Q) (Icc 0 ℓ) := hasUnitSpeedOn_lengthParam hab hcm hMfin
  have hcQm : ContinuousOn (M.pt ∘ Q) (Icc 0 ℓ) :=
    (lipschitzOnWith_lengthParam hab hcm hMfin).continuousOn
  have hcQ : ContinuousOn Q (Icc 0 ℓ) := M.continuousOn_pt_comp_iff.1 hcQm
  have hQσ : ∀ τ ∈ Icc a b, Q (σ τ) = P τ := fun τ hτ =>
    congrArg M.unpt (lengthParam_variationOnFromTo hMfin hτ)
  have himg : σ '' Icc a b = Icc 0 ℓ := variationOnFromTo_image_Icc hab hcm hMfin
  have hbv : BoundedVariationOn Pm (Icc a b) := hMfin
  have hσmono : MonotoneOn σ (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ⟨le_rfl, hab⟩
  have hσa : σ a = 0 := variationOnFromTo.self _ _ _
  have hσb : σ b = ℓ := by
    simp only [hσ, hℓ, variationOnFromTo.eq_of_le _ _ hab, inter_self]
    rfl
  have hQ0 : Q 0 = P a := by rw [← hσa]; exact hQσ a ⟨le_rfl, hab⟩
  have hQℓ : Q ℓ = P b := by rw [← hσb]; exact hQσ b ⟨hab, le_rfl⟩
  have hQx : ∀ u ∈ Ioo 0 ℓ, Q u ≠ x := by
    intro u hu'
    have hu'' : u ∈ σ '' Icc a b := by rw [himg]; exact Ioo_subset_Icc_self hu'
    obtain ⟨τ, hτ, rfl⟩ := hu''
    have hτa : τ ≠ a := fun h => by rw [h, hσa] at hu'; exact lt_irrefl _ hu'.1
    have hτb : τ ≠ b := fun h => by rw [h, hσb] at hu'; exact lt_irrefl _ hu'.2
    rw [hQσ τ hτ]
    exact hx τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτa), lt_of_le_of_ne hτ.2 hτb⟩
  have hEq : EqOn (D₁.pt ∘ P) ((D₁.pt ∘ Q) ∘ σ) (Icc a b) := fun τ hτ => by
    simp only [Function.comp_apply, hQσ τ hτ]
  calc singWeylScale ξ φ x M (P a) (P b) ≤ ∫⁻ t in Icc 0 ℓ, singWeight ξ φ x (Q t) :=
        singWeylScale_le hℓ0 hcQm hu hQ0 hQℓ
    _ = curveLength (D₁.pt ∘ Q) 0 ℓ := (hloc.curveLength_eq_lintegral_of_Ioo hu hcQ hQx).symm
    _ = curveLength (D₁.pt ∘ P) a b := by
        rw [curveLength_congr hEq, curveLength_comp_of_monotoneOn _ hσmono himg]

/-- **Step 5: identification** (packet PC4b item 1, local-model form). If `D₁` is a length metric that is locally,
away from `x`, a Weyl scaling of `M` by `e^{ξ φ}` (`IsLocalWeylModel`), and `ξ φ` is bounded below near `x`, then
`D₁ = e^{ξ φ}·M`, the singular Weyl scaling (weight `∞` at `x`). -/
theorem ofReal_eq_singWeylScale (hloc : IsLocalWeylModel ξ φ x M D₁) (hD₁ : D₁.IsLength)
    (hbdd : ∃ c r, 0 < r ∧ ∀ y, y ≠ x → dist y x < r → c ≤ ξ * φ y) (z w : Rd d) :
    ENNReal.ofReal (D₁.1 (z, w)) = singWeylScale ξ φ x M z w := by
  apply le_antisymm
  · refine le_singWeylScale fun L P hL hc hu h0 h1 => ?_
    have hcP : ContinuousOn P (Icc 0 L) := M.continuousOn_pt_comp_iff.1 hc
    by_cases hT : ∃ t ∈ Icc 0 L, P t = x
    · obtain ⟨t₁, t₂, h0t₁, ht₁₂, ht₂L, hP₁, hP₂, hb₁, hb₂⟩ := exists_first_last_hit hcP hT
      have e1 : ENNReal.ofReal (D₁.1 (z, x)) ≤ ∫⁻ t in Icc 0 t₁, singWeight ξ φ x (P t) := by
        calc ENNReal.ofReal (D₁.1 (z, x)) = edist (D₁.pt (P 0)) (D₁.pt (P t₁)) := by
              rw [ContMetric.edist_pt, h0, hP₁]
          _ ≤ curveLength (D₁.pt ∘ P) 0 t₁ := edist_le_curveLength _ h0t₁
          _ = _ := hloc.curveLength_eq_lintegral_of_Ioo
              (hasUnitSpeedOn_mono_Icc hu le_rfl (ht₁₂.trans ht₂L))
              (hcP.mono (Icc_subset_Icc le_rfl (ht₁₂.trans ht₂L))) fun t ht => hb₁ t ⟨ht.1.le, ht.2⟩
      have e2 : ENNReal.ofReal (D₁.1 (x, w)) ≤ ∫⁻ t in Icc t₂ L, singWeight ξ φ x (P t) := by
        calc ENNReal.ofReal (D₁.1 (x, w)) = edist (D₁.pt (P t₂)) (D₁.pt (P L)) := by
              rw [ContMetric.edist_pt, h1, hP₂]
          _ ≤ curveLength (D₁.pt ∘ P) t₂ L := edist_le_curveLength _ ht₂L
          _ = _ := hloc.curveLength_eq_lintegral_of_Ioo
              (hasUnitSpeedOn_mono_Icc hu (h0t₁.trans ht₁₂) le_rfl)
              (hcP.mono (Icc_subset_Icc (h0t₁.trans ht₁₂) le_rfl)) fun t ht => hb₂ t ⟨ht.1, ht.2.le⟩
      calc ENNReal.ofReal (D₁.1 (z, w))
          ≤ ENNReal.ofReal (D₁.1 (z, x)) + ENNReal.ofReal (D₁.1 (x, w)) := by
            rw [← ENNReal.ofReal_add (D₁.nonneg _ _) (D₁.nonneg _ _)]
            exact ENNReal.ofReal_le_ofReal (D₁.apply_triangle z x w)
        _ ≤ (∫⁻ t in Icc 0 t₁, singWeight ξ φ x (P t)) +
            ∫⁻ t in Icc t₂ L, singWeight ξ φ x (P t) := add_le_add e1 e2
        _ ≤ (∫⁻ t in Icc 0 t₁, singWeight ξ φ x (P t)) +
            ∫⁻ t in Icc t₁ L, singWeight ξ φ x (P t) :=
            add_le_add le_rfl (lintegral_mono_set (Icc_subset_Icc ht₁₂ le_rfl))
        _ = ∫⁻ t in Icc 0 L, singWeight ξ φ x (P t) :=
            (setLIntegral_Icc_add _ h0t₁ (ht₁₂.trans ht₂L)).symm
    · push Not at hT
      calc ENNReal.ofReal (D₁.1 (z, w)) = edist (D₁.pt (P 0)) (D₁.pt (P L)) := by
            rw [ContMetric.edist_pt, h0, h1]
        _ ≤ curveLength (D₁.pt ∘ P) 0 L := edist_le_curveLength _ hL
        _ = _ := hloc.curveLength_eq_lintegral hL hu hcP hT
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨γ, hγ⟩ := hD₁ (D₁.pt z) (D₁.pt w) ε (NNReal.coe_pos.2 hε)
    set g : ℝ → Rd d := fun t => D₁.unpt (γ.extend t) with hg
    have hcg : ContinuousOn g (Icc 0 1) :=
      (D₁.continuous_unpt.comp γ.continuous_extend).continuousOn
    have hg0 : g 0 = z := by
      show D₁.unpt (γ.extend 0) = z
      rw [Path.extend_zero]; rfl
    have hg1 : g 1 = w := by
      show D₁.unpt (γ.extend 1) = w
      rw [Path.extend_one]; rfl
    have hlen : curveLength (D₁.pt ∘ g) 0 1 ≤ ENNReal.ofReal (D₁.1 (z, w)) + ε := by
      have : curveLength (D₁.pt ∘ g) 0 1 = pathLength γ := rfl
      rw [this, ← ContMetric.edist_pt, ← ENNReal.ofReal_coe_nnreal]
      exact hγ
    obtain ⟨m, hm⟩ := hloc.exists_lt_of_isCompact hbdd (isCompact_Icc.image_of_continuousOn hcg)
    have hm' : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ x → m < ξ * φ (g t) := fun t ht hne =>
      hm (g t) ⟨t, ht, rfl⟩ hne
    refine le_trans ?_ hlen
    by_cases hT : ∃ t ∈ Icc (0 : ℝ) 1, g t = x
    · obtain ⟨t₁, t₂, h0t₁, ht₁₂, ht₂1, hP₁, hP₂, hb₁, hb₂⟩ := exists_first_last_hit hcg hT
      have hsub₁ : Icc 0 t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (ht₁₂.trans ht₂1)
      have hsub₂ : Icc t₂ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (h0t₁.trans ht₁₂) le_rfl
      have s1 : singWeylScale ξ φ x M z x ≤ curveLength (D₁.pt ∘ g) 0 t₁ := by
        have := hloc.singWeylScale_le_curveLength h0t₁ (hcg.mono hsub₁)
          (fun t ht => hb₁ t ⟨ht.1.le, ht.2⟩)
          (fun t ht => hm' t (hsub₁ (Ioo_subset_Icc_self ht)) (hb₁ t ⟨ht.1.le, ht.2⟩))
        rwa [hg0, hP₁] at this
      have s2 : singWeylScale ξ φ x M x w ≤ curveLength (D₁.pt ∘ g) t₂ 1 := by
        have := hloc.singWeylScale_le_curveLength ht₂1 (hcg.mono hsub₂)
          (fun t ht => hb₂ t ⟨ht.1, ht.2.le⟩)
          (fun t ht => hm' t (hsub₂ (Ioo_subset_Icc_self ht)) (hb₂ t ⟨ht.1, ht.2.le⟩))
        rwa [hP₂, hg1] at this
      calc singWeylScale ξ φ x M z w
          ≤ singWeylScale ξ φ x M z x + singWeylScale ξ φ x M x w := singWeylScale_triangle x
        _ ≤ curveLength (D₁.pt ∘ g) 0 t₁ + curveLength (D₁.pt ∘ g) t₂ 1 := add_le_add s1 s2
        _ ≤ curveLength (D₁.pt ∘ g) 0 t₁ + curveLength (D₁.pt ∘ g) t₁ 1 :=
            add_le_add le_rfl (curveLength_mono _ ht₁₂ le_rfl)
        _ = curveLength (D₁.pt ∘ g) 0 1 := curveLength_add _ h0t₁ (ht₁₂.trans ht₂1)
    · push Not at hT
      have := hloc.singWeylScale_le_curveLength zero_le_one hcg
        (fun t ht => hT t (Ioo_subset_Icc_self ht))
        (fun t ht => hm' t (Ioo_subset_Icc_self ht) (hT t (Ioo_subset_Icc_self ht)))
      rwa [hg0, hg1] at this

/-- In an open `U ∌ x`, `D₁` and the Weyl scaling `E = e^{ξ ψ}·M` by any continuous `ψ = φ` on `U` give the same
lengths to curves in `U`. -/
theorem curveLength_eq_of_mapsTo (hloc : IsLocalWeylModel ξ φ x M D₁) {U : Set (Rd d)}
    (hU : IsOpen U) (hxU : x ∉ U) {ψ : C(Rd d, ℝ)} (hψ : ∀ u ∈ U, ψ u = φ u) {E : ContMetric d}
    (hE : ∀ a b, ENNReal.ofReal (E.1 (a, b)) = weylScale ξ ψ M a b) {P : ℝ → Rd d} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn P (Icc a b)) (hPU : ∀ t ∈ Icc a b, P t ∈ U) :
    curveLength (D₁.pt ∘ P) a b = curveLength (E.pt ∘ P) a b := by
  have hloc' : ∀ τ ∈ Icc a b, ∃ ε > 0, ∀ s t, a ≤ s → s ≤ t → t ≤ b → τ - ε < s → t < τ + ε →
      curveLength (D₁.pt ∘ P) s t = curveLength (E.pt ∘ P) s t := by
    intro τ hτ
    have hyx : P τ ≠ x := fun h => hxU (h ▸ hPU τ hτ)
    obtain ⟨V, ψ', E', hV, hyV, -, hψ', hE', hint⟩ := hloc (P τ) hyx
    obtain ⟨ε, hε, hwin⟩ := exists_window_mapsTo hc hτ (hU.inter hV) ⟨hPU τ hτ, hyV⟩
    refine ⟨ε, hε, fun s t has _ htb hs ht => ?_⟩
    have hPW := hwin s t has htb hs ht
    have hcst : ContinuousOn P (Icc s t) := hc.mono (Icc_subset_Icc has htb)
    have hWint : ∀ u ∈ U ∩ V, ∀ v ∈ U ∩ V, E'.internal (U ∩ V) u v = E.internal (U ∩ V) u v :=
      fun u _ v _ => internal_weyl_eq_of_internal_eq (hU.inter hV) hE' hE (fun _ _ _ _ => rfl)
        (fun u hu => by rw [hψ' u hu.2, hψ u hu.1]) u v
    rw [curveLength_eq_of_internal_eq hint hcst fun r hr => (hPW r hr).2,
      curveLength_eq_of_internal_eq hWint hcst hPW]
  refine le_antisymm (le_of_local_le hab (fun s t u _ hst htu _ => (curveLength_add _ hst htu).symm)
    (fun s t u _ hst htu _ => (curveLength_add _ hst htu).symm) fun τ hτ => ?_)
    (le_of_local_le hab (fun s t u _ hst htu _ => (curveLength_add _ hst htu).symm)
    (fun s t u _ hst htu _ => (curveLength_add _ hst htu).symm) fun τ hτ => ?_)
  · obtain ⟨ε, hε, h⟩ := hloc' τ hτ
    exact ⟨ε, hε, fun s t h1 h2 h3 h4 h5 => (h s t h1 h2 h3 h4 h5).le⟩
  · obtain ⟨ε, hε, h⟩ := hloc' τ hτ
    exact ⟨ε, hε, fun s t h1 h2 h3 h4 h5 => (h s t h1 h2 h3 h4 h5).ge⟩

/-- **Internal metrics away from `x`** (packet PC4b item 1, last claim): on every open `U ∌ x`, the internal metric of
`D₁ = e^{ξ φ}·M` is that of the ordinary Weyl scaling `E = e^{ξ ψ}·M` by any continuous `ψ = φ` on `U`. -/
theorem internal_eq (hloc : IsLocalWeylModel ξ φ x M D₁) {U : Set (Rd d)} (hU : IsOpen U)
    (hxU : x ∉ U) {ψ : C(Rd d, ℝ)} (hψ : ∀ u ∈ U, ψ u = φ u) {E : ContMetric d}
    (hE : ∀ a b, ENNReal.ofReal (E.1 (a, b)) = weylScale ξ ψ M a b) (z w : Rd d) :
    D₁.internal U z w = E.internal U z w := by
  simp only [ContMetric.internal_eq_iInf_len, ContMetric.len_def]
  exact iInf_congr fun P => iInf_congr fun hc => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun hPU => hloc.curveLength_eq_of_mapsTo hU hxU hψ hE zero_le_one hc
      fun t ht => hPU ht

/-- The same, with the ordinary Weyl infimum over paths in `U`. -/
theorem internal_eq_weylScaleOn (hloc : IsLocalWeylModel ξ φ x M D₁) {U : Set (Rd d)}
    (hU : IsOpen U) (hxU : x ∉ U) {ψ : C(Rd d, ℝ)} (hψ : ∀ u ∈ U, ψ u = φ u) {E : ContMetric d}
    (hE : ∀ a b, ENNReal.ofReal (E.1 (a, b)) = weylScale ξ ψ M a b) (z w : Rd d) :
    D₁.internal U z w = weylScaleOn ξ ψ M U z w := by
  rw [hloc.internal_eq hU hxU hψ hE, weylScaleOn_eq_internal E hE hU]

end IsLocalWeylModel

end ConformalDimension.Rooting
