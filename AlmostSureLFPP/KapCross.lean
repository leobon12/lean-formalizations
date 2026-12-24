import AlmostSureLFPP.SkelB2
import AlmostSureLFPP.NzrMetric
import NonposCharge.Proofs.S14AxPath
import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S11MarA

/-!
# Step KAP, part 1: crossing costs of cubes, and what `Near` says about them

`crossT F α β = inf {F(x,y) : |x| ≤ α, |y| = β}` (library). For a length metric it depends only on the metric in `Q_β(0)` (`cross_le`): weights which are close to `1` on `Q_β` change it by a factor close to `1`.
`Cmp P C X Y`: if `X_n ≥ C⁻¹ Y_n` in the limit, then "`X_n` crosses the wide shell at cost `≤ a`, `Y_n` crosses the narrow one inside at cost `≥ a' > Ca`" has probability `→ 0`. `cmp_of_near`: `Near` gives this for `(D,T_n)` and for `(T_n,D)`, without any weight.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Kap
variable {d : ℕ}

/-! ### Crossing costs -/

theorem crossT_le {F : Space d × Space d → ℝ≥0∞} {α β : ℝ} {x y : Space d} (hx : x ∈ cbox 0 α) (hy : y ∈ lsph 0 β) : crossT F α β ≤ F (x, y) :=
  (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- A curve from `Q_α` to the outside of the open cube `Q_β` crosses from `Q_α` to `∂Q_β` inside `Q_β`: only the weight on `Q_β` matters. -/
theorem cross_le {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {α β B : ℝ} (hαβ : α < β) (hwB : ∀ x ∈ cbox 0 β, w x ≤ B)
    {x y : Space d} (hx : x ∈ cbox 0 α) (hy : y ∉ obox 0 β) : crossT (weylMet E w) α β ≤ ENNReal.ofReal B * E (x, y) := by
  have hx0 : x ∈ obox 0 β := fun i => (hx i).trans_lt hαβ
  have hB : 0 < B := (hpos x).trans_le (hwB x fun i => (hx0 i).le)
  have hB0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hB0 ENNReal.ofReal_ne_top]
  have hu : intDist E univ x y = E (x, y) := by
    change AllChargeCovariance.intDist E univ x y = _
    exact ST.intDist_univ hE.isLength x y
  rw [← hu]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨l, P, hl, -, h0, h1, hlc, hlip⟩ := exists_unit_path hc
  have hPl := lip_iff.2 hlip
  have hP : E.IsCurve P 0 l := ⟨hl, hPl.continuousOn⟩
  have hlen : E.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hPl
  have hPc := isCurve_continuousOn hE hP
  -- the first time outside the open cube
  have hS : IsCompact (Icc (0 : ℝ) l ∩ P ⁻¹' (obox 0 β)ᶜ) :=
    isCompact_Icc.of_isClosed_subset (hPc.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl) inter_subset_left
  obtain ⟨t, ⟨ht, hto⟩, hleast⟩ := hS.exists_isLeast ⟨l, right_mem_Icc.2 hl, by rw [mem_preimage, h1]; exact hy⟩
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
    subst h
    exact hto (by rw [h0]; exact hx0)
  have hin : Icc 0 t ⊆ Icc 0 t ∩ P ⁻¹' cbox 0 β := by
    have h2 := (hPc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isClosed_cbox (0 : Space d) β)
    calc Icc 0 t = closure (Ico 0 t) := (closure_Ico ht0.ne).symm
      _ ⊆ _ := h2.closure_subset_iff.2 fun s hs => ⟨⟨hs.1, hs.2.le⟩, by
        by_contra h
        have h3 : P s ∉ obox 0 β := fun h3 => h (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h3)
        exact absurd (hleast ⟨⟨hs.1, hs.2.le.trans ht.2⟩, h3⟩) (not_le.2 hs.2)⟩
  have hP' : E.IsCurve P 0 t := Bind.isCurve_sub hP le_rfl ht.1 ht.2
  have hlen' : E.len P 0 t ≤ c := (Bind.len_mono E P le_rfl ht.2).trans (hlen.trans hlc.le)
  rw [ENNReal.div_le_iff hB0 ENNReal.ofReal_ne_top, mul_comm]
  calc crossT (weylMet E w) α β ≤ weylMet E w (P 0, P t) := crossT_le (h0 ▸ hx) ⟨(hin (right_mem_Icc.2 ht.1)).2, hto⟩
    _ ≤ (weylMet E w).len P 0 t := (weylMet E w).le_len _ ht.1
    _ = E.weightedLen w P 0 t := weylMet_len_eq hE hw hpos hP'
    _ ≤ ENNReal.ofReal B * E.len P 0 t := HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun s hs => hwB _ (hin hs).2
    _ ≤ ENNReal.ofReal B * c := mul_le_mul' le_rfl hlen'

theorem cross_self {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {α β : ℝ} (hαβ : α < β) {x y : Space d} (hx : x ∈ cbox 0 α) (hy : y ∉ obox 0 β) : crossT E α β ≤ E (x, y) := by
  have h := cross_le hE continuous_const (fun _ => one_pos) (B := 1) hαβ (fun _ _ => le_rfl) hx hy
  rwa [weylMet_one hE, ENNReal.ofReal_one, one_mul] at h

/-- the wide shell costs more -/
theorem cross_mono {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {α α' β' β : ℝ} (h1 : α ≤ α') (h2 : α' < β') (h3 : β' ≤ β) : crossT E α' β' ≤ crossT E α β :=
  le_iInf₂ fun _ hx => le_iInf₂ fun _ hy => cross_self hE h2 (fun i => (hx i).trans h1) fun h => hy.2 fun i => (h i).trans_le h3

/-- `X'` is `X` with a weight in `[B⁻¹,B]` near the shells: the two facts which are used -/
structure Wd (X X' : Space d × Space d → ℝ≥0∞) (B R : ℝ) : Prop where
  up : ∀ α β, α < β → β ≤ R → crossT X' α β ≤ ENNReal.ofReal B * crossT X α β
  low : ∀ α β, α < β → β ≤ R → ∀ x ∈ cbox (0 : Space d) α, ∀ y ∉ obox (0 : Space d) β, crossT X α β ≤ ENNReal.ofReal B * X' (x, y)

theorem mul_crossT {F : Space d × Space d → ℝ≥0∞} {k : ℝ≥0∞} (h0 : k ≠ 0) (h1 : k ≠ ∞) (α β : ℝ) : k * crossT F α β = ⨅ x ∈ cbox (0 : Space d) α, ⨅ y ∈ lsph (0 : Space d) β, k * F (x, y) := by
  simp only [crossT, setDist, ENNReal.mul_iInf_of_ne h0 h1]

/-- the weight `e^{ψg}`, `|g| ≤ η` on `Q_R` -/
theorem wd_weyl {ψ η R : ℝ} (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) (hg : ∀ x ∈ cbox (0 : Space d) R, |g x| ≤ η) : Wd E (weylMet E (expW ψ g)) (Real.exp (ψ * η)) R where
  up α β h hR := by
    rw [mul_crossT (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
    exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => cross_le hE (continuous_expW ψ g) (expW_pos ψ g) h (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((abs_le.1 (hg z fun i => (hz i).trans hR)).2) hψ.le)) hx hy.2
  low α β h hR x hx y hy := by
    have h1 := cross_le (weylMet_isLocallyRegular hE (continuous_expW ψ g) (expW_pos ψ g)) (continuous_expW ψ (-g)) (expW_pos ψ (-g)) h
      (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (show (-g) z ≤ η from neg_le.1 (abs_le.1 (hg z fun i => (hz i).trans hR)).1) hψ.le)) hx hy
    rw [weylMet_weylMet hE (continuous_expW ψ g) (expW_pos ψ g) (continuous_expW ψ (-g)) (expW_pos ψ (-g))] at h1
    have h2 : (fun z => expW ψ g z * expW ψ (-g) z) = fun _ : Space d => (1 : ℝ) := funext fun z => by
      simp only [expW]; rw [← Real.exp_add]; simp
    have h3 : (fun z => expW ψ (-g) z * expW ψ g z) = fun _ : Space d => (1 : ℝ) := funext fun z => by
      simp only [expW]; rw [← Real.exp_add]; simp
    first
      | rwa [h2, weylMet_one hE] at h1
      | rwa [h3, weylMet_one hE] at h1

theorem wd_self {B R : ℝ} (hB : 1 ≤ B) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) : Wd E E B R where
  up _ _ _ _ := le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hB)
  low _ _ h _ _ hx _ hy := (cross_self hE h hx hy).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hB))

/-! ### From `Near` to crossing costs -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- `X_n ≥ C⁻¹Y_n` in the limit, seen by crossing costs -/
def Cmp (P : Measure Ω) (C : ℝ) (X Y : ℕ → Ω → Space d × Space d → ℝ≥0∞) : Prop :=
  ∀ α α' β' β a a' : ℝ, 0 < α → α < α' → α' < β' → β' < β → 0 < a → C * a < a' → Tendsto (fun n => P {ω | crossT (X n ω) α β ≤ ENNReal.ofReal a ∧ ENNReal.ofReal a' ≤ crossT (Y n ω) α' β'}) atTop (𝓝 0)

open Appendix.EpigraphFun in
/-- the open set of pairs which is used -/
theorem open_pair {α α' β' β : ℝ} (r s : ℝ≥0∞) :
    IsOpen {p : LSC d × LSC d | p.1 ∈ miss (cbox 0 α ×ˢ lsph 0 β) r ∨ p.2 ∈ hit (obox 0 α' ×ˢ (cbox 0 β')ᶜ) s} :=
  ((isOpen_miss ((isCompact_cbox _ _).prod (isCompact_lsph _ _)) r).preimage continuous_fst).union
    ((isOpen_hit ((HigherDimLFPP.DGZ.isOpen_obox _ _).prod (HigherDimLFPP.DGZ.isClosed_cbox _ _).isOpen_compl) s).preimage continuous_snd)

open Appendix.EpigraphFun in
/-- deterministic step: in the open set the event is impossible; and pairs with `Y ≤ C X` are in the open set -/
theorem not_event {X Y : Space d × Space d → ℝ≥0∞} {X' Y' : LSC d} {B α α' β' β a a' : ℝ} (hB : 1 < B) (h1 : α < α') (h2 : α' < β') (h3 : β' < β) (ha : 0 < a) (hX : Wd X X' B β) (hY : Wd Y Y' B β)
    (h : X' ∈ miss (cbox 0 α ×ˢ lsph 0 β) (ENNReal.ofReal (B ^ 2 * a)) ∨ Y' ∈ hit (obox 0 α' ×ˢ (cbox 0 β')ᶜ) (ENNReal.ofReal (a' / B))) :
    ¬ (crossT X α β ≤ ENNReal.ofReal a ∧ ENNReal.ofReal a' ≤ crossT Y α' β') := by
  have hB0 : 0 < B := one_pos.trans hB
  rintro ⟨h4, h5⟩
  rcases h with h | ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
  · have h6 : ENNReal.ofReal (B ^ 2 * a) ≤ crossT X' α β := le_iInf₂ fun x hx => le_iInf₂ fun y hy => (h (x, y) ⟨hx, hy⟩).le
    have h7 := h6.trans ((hX.up α β (h1.trans (h2.trans h3)) le_rfl).trans (mul_le_mul_right h4 _))
    rw [← ENNReal.ofReal_mul hB0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
    nlinarith [mul_pos hB0 ha, mul_pos (mul_pos hB0 ha) (sub_pos.2 hB)]
  · have h6 := h5.trans (hY.low α' β' h2 h3.le x (fun i => (hx i).le) y fun h => hy fun i => (h i).le)
    have h7 : ENNReal.ofReal B * Y' (x, y) < ENNReal.ofReal B * ENNReal.ofReal (a' / B) := (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hB0).ne' ENNReal.ofReal_ne_top).2 h
    rw [← ENNReal.ofReal_mul hB0.le, mul_div_cancel₀ _ hB0.ne'] at h7
    exact absurd h6 (not_le.2 h7)

open Appendix.EpigraphFun in
theorem mem_open {X' Y' : LSC d} {B C α α' β' β a a' : ℝ} (ha : 0 < a) (h1 : α < α') (h3 : β' < β) (hC : 0 < C) (haa : C * (B ^ 2 * a) < a' / B)
    (h : ∀ p, Y' p ≤ ENNReal.ofReal C * X' p) : X' ∈ miss (cbox 0 α ×ˢ lsph 0 β) (ENNReal.ofReal (B ^ 2 * a)) ∨ Y' ∈ hit (obox 0 α' ×ˢ (cbox 0 β')ᶜ) (ENNReal.ofReal (a' / B)) := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hn1' : ∃ p ∈ cbox (0 : Space d) α ×ˢ lsph 0 β, X' p ≤ ENNReal.ofReal (B ^ 2 * a) := by
    by_contra hh
    push Not at hh
    exact hn1 hh
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hp⟩ := hn1'
  refine hn2 ⟨(x, y), ⟨fun i => (hx i).trans_lt h1, fun hy' => hy.2 fun i => (hy' i).trans_lt h3⟩, ?_⟩
  refine ((h _).trans (mul_le_mul_right hp _)).trans_lt ?_
  rw [← ENNReal.ofReal_mul hC.le]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 haa

/-- a factor `B > 1` with room -/
theorem exists_factor {C a a' : ℝ} (h : C * a < a') : ∃ B : ℝ, 1 < B ∧ C * (B ^ 2 * a) < a' / B := by
  have hc : Tendsto (fun B : ℝ => C * (B ^ 3 * a)) (𝓝[>] 1) (𝓝 (C * (1 ^ 3 * a))) := ((by fun_prop : Continuous fun B : ℝ => C * (B ^ 3 * a)).tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨B, h1, h2⟩ := ((hc.eventually (gt_mem_nhds (by simpa using h))).and self_mem_nhdsWithin).exists
  have hB : (1 : ℝ) < B := h2
  refine ⟨B, hB, (lt_div_iff₀ (by linarith)).2 ?_⟩
  calc C * (B ^ 2 * a) * B = C * (B ^ 3 * a) := by ring
    _ < a' := h1

theorem wd_ew {ψ η R : ℝ} (hψ : 0 < ψ) (hη : 0 ≤ η) {M : LSCMetric (Space d)} (hM : IsLocallyRegular M.toExtMetric) (g : C(Space d, ℝ)) (hg : ∀ x ∈ cbox (0 : Space d) R, |g x| ≤ η) :
    Wd M.toExtMetric (ewLSC ψ g M) (Real.exp (ψ * η)) R := by
  by_cases h : LowerSemicontinuous (expWeight ψ g M)
  · have h1 : (ewLSC ψ g M : Space d × Space d → ℝ≥0∞) = weylMet M.toExtMetric (expW ψ g) := by
      have h2 : ewLSC ψ g M = ⟨expWeight ψ g M, h⟩ := dite_eq_left h
      rw [h2]
      exact funext fun p => (hM.weylMet_apply (continuous_expW ψ g) (expW_pos ψ g) p).symm
    rw [h1]; exact wd_weyl hψ hM g hg
  · have h1 : (ewLSC ψ g M : Space d × Space d → ℝ≥0∞) = M.toExtMetric := by
      have h2 : ewLSC ψ g M = M.toEpigraph := dite_eq_right h
      rw [h2]; rfl
    rw [h1]; exact wd_self (Real.one_le_exp (by positivity)) hM

theorem wd_path {ψ η R : ℝ} (hψ : 0 < ψ) (φ g : C(Space d, ℝ)) (hg : ∀ x ∈ cbox (0 : Space d) R, |g x| ≤ η) : Wd (pathMet ψ φ) (pLSC ψ (φ + g)) (Real.exp (ψ * η)) R := by
  have h1 : (pLSC ψ (φ + g) : Space d × Space d → ℝ≥0∞) = weylMet (pathMet ψ φ) (expW ψ g) := by
    change (pathMet ψ (φ + g) : Space d × Space d → ℝ≥0∞) = _
    rw [pathMet_add]; rfl
  rw [h1]; exact wd_weyl hψ (pathMet_isLocallyRegular ψ φ) g hg

/-- **`Near` compares crossing costs** in both directions, without weights. -/
theorem cmp_of_near {P : Measure Ω} {ψ C : ℝ} (hψ : 0 < ψ) (hC : 1 ≤ C) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {D : Ω → LSCMetric (Space d)} (hD : ∀ᵐ ω ∂P, IsLocallyRegular (D ω).toExtMetric)
    {φ : ℕ → Ω → C(Space d, ℝ)} (h : Near P ψ C f D φ) :
    Cmp P C (fun _ ω => (D ω).toExtMetric) (fun n ω => pathMet ψ (φ n ω)) ∧ Cmp P C (fun n ω => pathMet ψ (φ n ω)) (fun _ ω => (D ω).toExtMetric) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  constructor
  all_goals
    intro α α' β' β a a' h0 h1 h2 h3 ha haa
    obtain ⟨B, hB, hBa⟩ := exists_factor haa
    have hη : 0 < Real.log B / ψ := div_pos (Real.log_pos hB) hψ
    have hBe : Real.exp (ψ * (Real.log B / ψ)) = B := by rw [mul_div_cancel₀ _ hψ.ne', Real.exp_log (one_pos.trans hB)]
    obtain ⟨i, hi⟩ := hf 0 β _ hη
    have hi' : ∀ x ∈ cbox (0 : Space d) β, |f i x| ≤ Real.log B / ψ := fun x hx => by simpa using hi x hx
    have hO := open_pair (d := d) (α := α) (α' := α') (β' := β') (β := β) (ENNReal.ofReal (B ^ 2 * a)) (ENNReal.ofReal (a' / B))
  · have key := h.near _ (hO.preimage (continuous_apply i)) fun p hp => by
      have hp' := mem_open (X' := (p i).1) (Y' := (p i).2) ha h1 h3 hC0 hBa fun x => (hp i x).2
      exact hp'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => bot_le) fun n => ?_
    refine measure_mono_ae ?_
    filter_upwards [hD] with ω hω hev hU
    exact not_event hB h1 h2 h3 ha (hBe ▸ wd_ew hψ hη.le hω (f i) hi') (hBe ▸ wd_path hψ (φ n ω) (f i) hi') hU hev
  · have key := h.near _ ((hO.preimage continuous_swap).preimage (continuous_apply i)) fun p hp => by
      have hp' := mem_open (X' := (p i).2) (Y' := (p i).1) ha h1 h3 hC0 hBa fun x => by
        have h5 := mul_le_mul_right (hp i x).1 (ENNReal.ofReal C)
        rwa [← mul_assoc, ← ENNReal.ofReal_mul hC0.le, mul_inv_cancel₀ hC0.ne', ENNReal.ofReal_one, one_mul] at h5
      exact hp'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => bot_le) fun n => ?_
    refine measure_mono_ae ?_
    filter_upwards [hD] with ω hω hev hU
    exact not_event hB h1 h2 h3 ha (hBe ▸ wd_path hψ (φ n ω) (f i) hi') (hBe ▸ wd_ew hψ hη.le hω (f i) hi') hU hev

end AlmostSureLFPP.Kap
