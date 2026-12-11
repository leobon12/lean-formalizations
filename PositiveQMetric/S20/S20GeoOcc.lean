import PositiveQMetric.S20.B2_Inputs
import PositiveQMetric.S15.SpanPower
import LQGMetric.Metric.CurveNatural
import PositiveQMetric.S20.SmallReplacements
import PositiveQMetric.S15.BridgedSpanObstruction
import PositiveQMetric.S08.GeodAttachDensity
import PositiveQMetric.S08.GeodAttachLocal
import PositiveQMetric.S18.T18PDc3aShell
import PositiveQMetric.Interfaces.TranslationLaw
import PositiveQMetric.Interfaces.I16Geometry

/-!
# S20-GeoOcc: `S20GeodesicOccupationInput` for canonical rules (Lemma 13.13 at every geodesic point)

Target: `S20GeodesicOccupationInput (i11Law p) (i11Metric E)` (`S20/B2_Inputs.lean:40`), the
SV-20.9 input of `s20_09_ae_smallReplacements` and `s20_ae_protected_trees` (PR-SV-20-B2), for
every canonical PreStrong rule `E` under `0 < Q p`: **`s20GeodesicOccupationInput_holds`**; on any
probability space carrying the field: `s20GeodesicOccupationInput_holds_of_map`.

Route (paper Lemma 13.13, text 3398–3422, interior half; SV-15.12):
* deterministic, one sample (`s20go_occupation_of_shells`): if at a point `x = J(t)` at least
  half of the scales `64^{-(M+2+i)}`, `i < M`, carry an all-arm annulus about `x`
  (`S20goShellAt`, for every window `M ≥ M₀`), then along the arclength reparametrization of the
  geodesic (`s20go_geodesic_arclength`, copied from `S20/InteriorSpan.lean`) the visit span of
  `cbox x r` contracts by `q < 1` at each good scale below the endpoints' distance
  (`S15.nested_shell_span_bound`), hence `≤ L q^n` at `r = 64^{-4n}` (`s20go_count`) and
  `≤ C r^β` (`s20go_power`); the span bounds `E(J σ, J σ')`;
* probabilistic: T08-GA's all-point window density (`t08ga_density`: failure `≤ Cc e^{-M}`,
  uniformly over canonical PreStrong rules) is summable, so Borel–Cantelli gives every window
  `M ≥ M₀(h)` at every point of the middle shell `1 ≤ |x|_∞ ≤ 2` (`s20go_ae_shell_unit`; vertex
  shells about nearby `z` give annuli about `x`, `s20go_window_le`, and the constraint `K_{0,1}`
  is dropped, `s20go_allArm_univ`); the law-preserving shift `T_v` and the canonical translation
  identity move this to the middle shell about every integer point `v` (`s20go_ae_shell_shift`),
  which cover `ℝ^d` (`s20go_ae_shell_all`).

No named hypothesis: everything is proved from `0 < Q p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox cbox)

namespace PositiveQMetric

variable {d : ℕ}

/-- Arclength reparametrization of a finite canonical geodesic, in the form of SV-15.12
(verbatim copy of `s20_geodesic_arclength` in `S20/InteriorSpan.lean`, which cannot be imported
next to `S20/B2_Inputs.lean`: both import chains define `PositiveQMetric.s20Grid`). -/
theorem s20go_geodesic_arclength {E : ExtMetric (Space d)} (hval : Continuous E.val)
    (hlenE : E.IsLength) {J : ℝ → Space d} {c e : ℝ} (hce : c < e) (hJc : E.IsCurve J c e)
    (hfin : E.len J c e ≠ ∞)
    (hgeo : ∀ a b, c ≤ a → a ≤ b → b ≤ e → E.len J a b = E (J a, J b)) :
    ∃ (P : ℝ → Space d) (L : ℝ), 0 ≤ L ∧ E.IsCurve P 0 L ∧ ContinuousOn P (Icc 0 L) ∧
      E.len P 0 L < ∞ ∧
      (∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
        E.weighted (fun _ => (1 : ℝ)) continuous_const (fun _ => one_pos) (P i, P j) =
          ENNReal.ofReal |i - j|) ∧
      P 0 = J c ∧ P L = J e ∧
      ∀ s ∈ Icc c e, ∀ s' ∈ Icc c e, ∀ K : Set (Space d), J s ∈ K → J s' ∈ K →
        E (J s, J s') ≤ ENNReal.ofReal (S15.visitSpan P L K) := by
  set γ : ℝ → E.Space := E.pt ∘ J with hγdef
  have hγc : ContinuousOn γ (Icc c e) := hJc.2
  have hγL : curveLength γ c e ≠ ∞ := hfin
  have hbv : BoundedVariationOn γ (Icc c e) := hγL
  set L : ℝ := (curveLength γ c e).toReal with hLdef
  set σ : ℝ → ℝ := variationOnFromTo γ (Icc c e) c with hσdef
  set lp : ℝ → E.Space := lengthParam γ c e with hlpdef
  set P : ℝ → Space d := fun τ => E.val (lp τ) with hPdef
  have hcI : c ∈ Icc c e := ⟨le_rfl, hce.le⟩
  have heI : e ∈ Icc c e := ⟨hce.le, le_rfl⟩
  have hσJ : ∀ t ∈ Icc c e, P (σ t) = J t := fun t ht => by
    simp only [hPdef, hlpdef, hσdef]
    rw [lengthParam_variationOnFromTo hγL ht]
    rfl
  have himg := variationOnFromTo_image_Icc hce.le hγc hγL
  have hσmem : ∀ t ∈ Icc c e, σ t ∈ Icc 0 L := fun t ht => by
    rw [hσdef, hLdef, ← himg]
    exact mem_image_of_mem _ ht
  have hsurj : ∀ τ ∈ Icc 0 L, ∃ t ∈ Icc c e, σ t = τ := fun τ hτ => by
    rw [hLdef, ← himg] at hτ
    exact hτ
  -- original distances are differences of arclength
  have hdist : ∀ s ∈ Icc c e, ∀ s' ∈ Icc c e, s ≤ s' →
      E (J s, J s') = ENNReal.ofReal (σ s' - σ s) := by
    intro s hs s' hs' hss'
    have hadd := variationOnFromTo.add hbv.locallyBoundedVariationOn hcI hs hs'
    have heq := variationOnFromTo.eq_of_le γ (Icc c e) hss'
    have hsub : Icc c e ∩ Icc s s' = Icc s s' :=
      inter_eq_right.mpr (Icc_subset_Icc hs.1 hs'.2)
    have hfin' : curveLength γ s s' ≠ ∞ :=
      ne_top_of_le_ne_top hγL (eVariationOn.mono _ (Icc_subset_Icc hs.1 hs'.2))
    rw [← hgeo s s' hs.1 hss' hs'.2]
    show curveLength γ s s' = _
    rw [show σ s' - σ s = variationOnFromTo γ (Icc c e) s s' by
      simp only [hσdef]; linarith, heq, hsub]
    unfold curveLength at hfin' ⊢
    rw [ENNReal.ofReal_toReal hfin']
  have hdist' : ∀ s ∈ Icc c e, ∀ s' ∈ Icc c e,
      E (J s, J s') = ENNReal.ofReal |σ s - σ s'| := by
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · have hm := (variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn hcI) hs hs' h
      rw [hdist s hs s' hs' h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
    · have hm := (variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn hcI) hs' hs h
      rw [E.comm, hdist s' hs' s hs h, abs_of_nonneg (sub_nonneg.mpr hm)]
  have hσc : σ c = 0 := variationOnFromTo.self γ (Icc c e) c
  have hσe : σ e = L := by
    simp only [hσdef, hLdef]
    rw [variationOnFromTo.eq_of_le γ (Icc c e) hce.le, inter_self]
    rfl
  have hlpc : ContinuousOn lp (Icc 0 L) :=
    (lipschitzOnWith_lengthParam hce.le hγc hγL).continuousOn
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  refine ⟨P, L, hL0, ⟨hL0, hlpc⟩, hval.comp_continuousOn hlpc, ?_, ?_, ?_, ?_, ?_⟩
  · show curveLength lp 0 L < ∞
    rw [hlpdef, hLdef, curveLength_lengthParam hce.le hγc hγL]
    exact lt_top_iff_ne_top.mpr hγL
  · intro i hi j hj
    obtain ⟨si, hsi, rfl⟩ := hsurj i hi
    obtain ⟨sj, hsj, rfl⟩ := hsurj j hj
    rw [ExtMetric.weighted_apply, hσJ si hsi, hσJ sj hsj]
    have h1 := E.weightedDistOn_const univ (one_pos : (0 : ℝ) < 1)
      ⟨J si, mem_univ _⟩ ⟨J sj, mem_univ _⟩
    simp only at h1
    rw [h1, ENNReal.ofReal_one, one_mul, E.internal_univ hlenE, hdist' si hsi sj hsj]
  · have := hσJ c hcI
    rwa [hσc] at this
  · have := hσJ e heI
    rwa [hσe] at this
  · intro s hs s' hs' K hK hK'
    rw [hdist' s hs s' hs']
    apply ENNReal.ofReal_le_ofReal
    have hv : σ s ∈ S15.visitTimes P L K := ⟨hσmem s hs, by
      show P (σ s) ∈ K; rw [hσJ s hs]; exact hK⟩
    have hv' : σ s' ∈ S15.visitTimes P L K := ⟨hσmem s' hs', by
      show P (σ s') ∈ K; rw [hσJ s' hs']; exact hK'⟩
    have hne : (S15.visitTimes P L K).Nonempty := ⟨_, hv⟩
    have hsup1 := le_csSup (S15.visitTimes_bddAbove P L K) hv
    have hsup2 := le_csSup (S15.visitTimes_bddAbove P L K) hv'
    have hinf1 := csInf_le (S15.visitTimes_bddBelow P L K) hv
    have hinf2 := csInf_le (S15.visitTimes_bddBelow P L K) hv'
    simp only [S15.visitSpan, ite_eq_left hne]
    rw [abs_le]
    constructor <;> linarith

/-! ### Dropping the constraint of an all-arm annulus -/

/-- The first exit of a continuous arm from an open set. -/
theorem s20go_first_exit {X : Type*} [TopologicalSpace X] {P : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hPc : ContinuousOn P (Icc a b)) {O : Set X} (hO : IsOpen O) (hPb : P b ∉ O) :
    ∃ b' ∈ Icc a b, P b' ∉ O ∧ ∀ u ∈ Ico a b', P u ∈ O := by
  set S := Icc a b ∩ P ⁻¹' Oᶜ with hS
  have hSc : IsClosed S := hPc.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hPb⟩
  have hbdd : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hbdd
  refine ⟨sInf S, hmem.1, hmem.2, fun u hu => ?_⟩
  by_contra hPu
  have hu' : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hPu⟩
  exact absurd (csInf_le hbdd hu') (not_le.mpr hu.2)

/-- An arm truncated at its first exit stays in the closure of the outer region (or is the
starting point, in the hole). -/
theorem s20go_maps_trunc {X : Type*} [TopologicalSpace X] {R : ℝ → X} {a b' : ℝ}
    (hRc : ContinuousOn R (Icc a b')) {hole O K : Set X}
    (hholeK : hole ⊆ K) (hOK : closure O ⊆ K) (hRa : R a ∈ hole)
    (hRin : ∀ u ∈ Ico a b', R u ∈ O) : MapsTo R (Icc a b') K := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with hub | hub
  · rcases eq_or_lt_of_le hu.1 with hau | hau
    · rw [← hau]; exact hholeK hRa
    · apply hOK
      have hne : a ≠ u := hau.ne
      have hcl : closure (Ico a u) = Icc a u := closure_Ico hne
      have hcont : ContinuousOn R (closure (Ico a u)) := by
        rw [hcl]; exact hRc.mono (Icc_subset_Icc le_rfl hub.le)
      have h1 : R u ∈ R '' closure (Ico a u) := ⟨u, by rw [hcl]; exact ⟨hau.le, le_rfl⟩, rfl⟩
      have h2 := hcont.image_closure h1
      refine closure_mono ?_ h2
      rintro _ ⟨v, hv, rfl⟩
      exact hRin v ⟨hv.1, hv.2.trans_le hub.le⟩
  · exact hOK (subset_closure (hRin u ⟨hu.1, hub⟩))

/-- **The constraint of an all-arm annulus can be dropped** when the hole and the closure of the
(open) outer region lie in the constraint: every arm truncated at its first exit from the outer
region is a constrained arm, and truncation only shortens arms. -/
theorem s20go_allArm_univ {D : ExtMetric (Space d)} {hole outer buffer K : Set (Space d)}
    {C : ℝ} (h : S15.AllArmAnnulus D hole outer buffer K C) (hO : IsOpen outer)
    (hholeK : hole ⊆ K) (houterK : closure outer ⊆ K) :
    S15.AllArmAnnulus D hole outer buffer univ C := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf _ _ hPa hPb hQa hQb
  obtain ⟨b', hb', hPb', hPin⟩ := s20go_first_exit hP.1 hPc hO hPb
  obtain ⟨e', he', hQe', hQin⟩ := s20go_first_exit hQ.1 hQc hO hQb
  have hsubP : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl hb'.2
  have hsubQ : Icc c e' ⊆ Icc c e := Icc_subset_Icc le_rfl he'.2
  have hlenP : D.len P a b' ≤ D.len P a b := eVariationOn.mono _ hsubP
  have hlenQ : D.len Q c e' ≤ D.len Q c e := eVariationOn.mono _ hsubQ
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2, h3⟩ :=
    h P Q a b' c e' ⟨hb'.1, hP.2.mono hsubP⟩ ⟨he'.1, hQ.2.mono hsubQ⟩ (hPc.mono hsubP)
      (hQc.mono hsubQ) (hlenP.trans_lt hPf) (hlenQ.trans_lt hQf)
      (s20go_maps_trunc (hPc.mono hsubP) hholeK houterK hPa hPin)
      (s20go_maps_trunc (hQc.mono hsubQ) hholeK houterK hQa hQin) hPa hPb' hQa hQe'
  refine ⟨u, hsubP hu, v, hsubQ hv, γ, s, t, hγ, fun τ hτ => ⟨(hγK hτ).1, mem_univ _⟩, h1, h2,
    h3.trans ?_⟩
  gcongr

/-! ### A power law from a geometric bound -/

/-- A monotone function bounded by `A q^n` at the scales `b^{-n}`, `n ≥ n₀`, is bounded by a
positive power near zero. -/
theorem s20go_power {T : ℝ → ℝ} {b A q : ℝ} (hb : 1 < b) (hA : 0 ≤ A) (hq0 : 0 < q)
    (hq1 : q < 1) (hmono : ∀ s s', 0 < s → s ≤ s' → T s ≤ T s') {n₀ : ℕ}
    (hgeo : ∀ n : ℕ, n₀ ≤ n → T (1 / b ^ n) ≤ A * q ^ n) :
    ∃ C β ρ₀ : ℝ, 0 ≤ C ∧ 0 < β ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ → T ρ ≤ C * ρ ^ β := by
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  set β := -Real.log q / Real.log b with hβ
  have hβpos : 0 < β := div_pos (neg_pos.mpr hlogq) hlogb
  have hbn : ∀ n : ℕ, 0 < b ^ n := fun n => pow_pos hb0 n
  refine ⟨A * b ^ β, β, 1 / b ^ n₀, by positivity, hβpos, by positivity, fun ρ hρ hρρ₀ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρρ₀.le.trans (div_le_one_of_le₀ (one_le_pow₀ hb.le) (hbn n₀).le)
  obtain ⟨m, hm1, hm2⟩ := S15.exists_scale_index one_pos hb hρ hρ1
  have hmn : n₀ ≤ m := by
    by_contra hlt
    push Not at hlt
    have : 1 / b ^ n₀ ≤ 1 / b ^ (m + 1) :=
      one_div_le_one_div_of_le (hbn _) (pow_le_pow_right₀ hb.le (by omega))
    linarith
  have hq_eq : q ^ m = (1 / b ^ m) ^ β := by
    rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv, Real.log_pow, hβ]
    have : -(↑m * Real.log b) * (-Real.log q / Real.log b) = Real.log (q ^ m) := by
      rw [Real.log_pow]; field_simp
    rw [this, Real.exp_log (pow_pos hq0 m)]
  have hlt : 1 / b ^ m ≤ b * ρ := by
    have e : 1 / b ^ m = b * (1 / b ^ (m + 1)) := by
      rw [pow_succ]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hm1.le hb0.le
  calc T ρ ≤ T (1 / b ^ m) := hmono _ _ hρ hm2
    _ ≤ A * q ^ m := hgeo m hmn
    _ = A * (1 / b ^ m) ^ β := by rw [hq_eq]
    _ ≤ A * (b * ρ) ^ β := by
        gcongr
    _ = A * b ^ β * ρ ^ β := by rw [Real.mul_rpow hb0.le hρ.le, mul_assoc]

/-! ### Shells at a point give the occupation bound of Lemma 13.13 -/

open Classical in
/-- **Per-point shell density** (the T08-GA windows): a coefficient `C ≥ 0` and `M₀` such that
for every `M ≥ M₀`, at least half of the `M` scales `64^{-(M+2+i)}`, `i < M`, carry an
(unconstrained) all-arm annulus about `x` with hole `cbox x r` and outer box `obox x (64 r)`. -/
def S20goShellAt (A : ExtMetric (Space d)) (x : Space d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    M ≤ 2 * ((Finset.range M).filter (fun i =>
      S15.AllArmAnnulus A (cbox x (1 / 64 ^ (M + 2 + i)))
        (obox x (64 * (1 / 64 ^ (M + 2 + i)))) univ univ C)).card

/-- The counting step: the window count at `M = (m-2)/2` injects into the shells
`n₁ ≤ k < m`. -/
theorem s20go_count {good : ℕ → Prop} [DecidablePred good] {M₀ n₁ n : ℕ}
    (hdens : ∀ M : ℕ, M₀ ≤ M → M ≤ 2 * ((Finset.range M).filter (fun i => good (M + 2 + i))).card)
    (hn : 2 * max M₀ n₁ + 2 ≤ 4 * n) :
    n ≤ ((Finset.range (4 * n - n₁)).filter (fun k => good (n₁ + k))).card := by
  set m := 4 * n with hm
  set M := (m - 2) / 2 with hM
  have hM₀ : M₀ ≤ M := by have := le_max_left M₀ n₁; omega
  have hMn₁ : n₁ ≤ M := by have := le_max_right M₀ n₁; omega
  have h1 := hdens M hM₀
  have h2 : ((Finset.range M).filter (fun i => good (M + 2 + i))).card ≤
      ((Finset.range (m - n₁)).filter (fun k => good (n₁ + k))).card := by
    refine Finset.card_le_card_of_injOn (fun i => M + 2 + i - n₁) (fun i hi => ?_) ?_
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
      refine ⟨by omega, ?_⟩
      have : n₁ + (M + 2 + i - n₁) = M + 2 + i := by omega
      rw [this]; exact hi.2
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      simp only at hij
      omega
  omega

/-- **Lemma 13.13 at one point of one geodesic from the shells about that point.** -/
theorem s20go_occupation_at {A : ExtMetric (Space d)} (hval : Continuous A.val)
    (hlen : A.IsLength) {J : ℝ → Space d} {c e : ℝ} (hJ : S20GeodesicPiece A J c e) {t : ℝ}
    (ht : t ∈ Ioo c e) (hsh : S20goShellAt A (J t)) :
    ∃ C β ρ₀ : ℝ, 0 ≤ C ∧ 0 < β ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ →
      ∀ σ ∈ Icc c e, ∀ σ' ∈ Icc c e, J σ ∈ obox (J t) ρ → J σ' ∈ obox (J t) ρ →
        A (J σ, J σ') ≤ ENNReal.ofReal (C * ρ ^ β) := by
  classical
  obtain ⟨hce, hJc, _hJcont, hinj, hfin, hgeo⟩ := hJ
  set x := J t with hx
  obtain ⟨C, hC, M₀, hdens⟩ := hsh
  obtain ⟨P, L, hL0, hPc, hPcont, hPfin, hspeed, hP0, hPL, hspan⟩ :=
    s20go_geodesic_arclength hval hlen hce hJc hfin hgeo
  have hcI : c ∈ Icc c e := ⟨le_rfl, hce.le⟩
  have heI : e ∈ Icc c e := ⟨hce.le, le_rfl⟩
  have htI : t ∈ Icc c e := Ioo_subset_Icc_self ht
  have hδc : 0 < s20Rad (J c - x) := by
    rcases (s20Rad_nonneg (J c - x)).eq_or_lt with h | h
    · exact absurd (hinj hcI htI (s20Rad_sub_eq_zero h.symm)) ht.1.ne
    · exact h
  have hδe : 0 < s20Rad (J e - x) := by
    rcases (s20Rad_nonneg (J e - x)).eq_or_lt with h | h
    · exact absurd (hinj heI htI (s20Rad_sub_eq_zero h.symm)) ht.2.ne'
    · exact h
  set δ := min (s20Rad (J c - x)) (s20Rad (J e - x)) with hδdef
  have hδ : 0 < δ := lt_min hδc hδe
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, 64 * (1 / 64 ^ n) ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 64 by positivity)
      (show (1 / 64 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    linarith
  have hout : ∀ y : Space d, δ ≤ s20Rad (y - x) → ∀ k : ℕ, y ∉ obox x (64 * (1 / 64 ^ (n₁ + k))) := by
    intro y hy k hyb
    have hle : (64 : ℝ) * (1 / 64 ^ (n₁ + k)) ≤ 64 * (1 / 64 ^ n₁) := by
      gcongr
      all_goals norm_num
    have := (s20_mem_obox_iff (by positivity)).mp hyb
    exact lt_irrefl _ (lt_of_lt_of_le this (hle.trans (hn₁.trans hy)))
  set q : ℝ := max (1 / 2) (S15.shellContraction 1 1 C) with hqdef
  have hsc := S15.shellContraction_bounds (lower := 1) (upper := 1) one_pos zero_le_one hC
  have hq0 : 0 < q := lt_max_of_lt_left (by norm_num)
  have hq1 : q < 1 := max_lt (by norm_num) hsc.2
  have hcontr : S15.shellContraction 1 1 C ≤ q := le_max_right _ _
  -- the geometric bound at the scales `64^{-4n}`
  have hgeom : ∀ n : ℕ, 2 * max M₀ n₁ + 2 ≤ n →
      S15.visitSpan P L (cbox x (1 / ((64 : ℝ) ^ 4) ^ n)) ≤ L * q ^ n := by
    intro n hn
    have hn' : 2 * max M₀ n₁ + 2 ≤ 4 * n := by omega
    have hnest := S15.nested_shell_span_bound A (fun _ => (1 : ℝ)) continuous_const
      (fun _ => one_pos) (lower := 1) (upper := 1) (C := C) (L := L) (outerRatio := 64)
      (q := q) one_pos zero_le_one hC (by norm_num) hq0.le hcontr (fun _ => le_rfl)
      (fun _ => le_rfl) x (fun k => 1 / 64 ^ (n₁ + k)) (fun k => by positivity)
      (fun k => by
        rw [show n₁ + (k + 1) = (n₁ + k) + 1 by ring, pow_succ]
        field_simp
        exact le_rfl)
      (fun k => decide (S15.AllArmAnnulus A (cbox x (1 / 64 ^ (n₁ + k)))
        (obox x (64 * (1 / 64 ^ (n₁ + k)))) univ univ C))
      (fun _ => univ) (fun k hk => of_decide_eq_true hk) P hPc hPcont hPfin
      (fun k => ⟨by rw [hP0]; exact hout _ (min_le_left _ _) k,
        by rw [hPL]; exact hout _ (min_le_right _ _) k⟩) hspeed 0 (4 * n - n₁)
    have hcount := s20go_count (good := fun k => S15.AllArmAnnulus A (cbox x (1 / 64 ^ k))
      (obox x (64 * (1 / 64 ^ k))) univ univ C) (M₀ := M₀) (n₁ := n₁) (n := n)
      (fun M hM => by
        have := hdens M hM
        convert this using 3) hn'
    have hrad : (1 : ℝ) / 64 ^ (n₁ + (0 + (4 * n - n₁))) = 1 / ((64 : ℝ) ^ 4) ^ n := by
      rw [← pow_mul]
      congr 2
      have := le_max_right M₀ n₁
      omega
    rw [hrad] at hnest
    refine hnest.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    refine pow_le_pow_of_le_one hq0.le hq1.le ?_
    refine hcount.trans (le_of_eq ?_)
    congr 1
    ext k
    simp
  -- the power law
  obtain ⟨Cs, β, ρ₀, hCs, hβ, hρ₀, hpow⟩ := s20go_power
    (T := fun s => S15.visitSpan P L (cbox x s)) (b := (64 : ℝ) ^ 4) (A := L) (q := q)
    (by norm_num) hL0 hq0 hq1
    (fun s s' _ hss' => S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono hss')) hgeom
  refine ⟨Cs, β, ρ₀, hCs, hβ, hρ₀, fun ρ hρ hρρ₀ σ hσ σ' hσ' hJσ hJσ' => ?_⟩
  calc A (J σ, J σ') ≤ ENNReal.ofReal (S15.visitSpan P L (cbox x ρ)) :=
        hspan σ hσ σ' hσ' _ (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hJσ)
          (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hJσ')
    _ ≤ ENNReal.ofReal (Cs * ρ ^ β) := ENNReal.ofReal_le_ofReal (hpow ρ hρ hρρ₀)

/-- **Lemma 13.13 for every geodesic of one sample**, from per-point shell densities at every
point, Euclidean continuity of the identity and the length property. -/
theorem s20go_occupation_of_shells {A : ExtMetric (Space d)} (hval : Continuous A.val)
    (hlen : A.IsLength) (hsh : ∀ x, S20goShellAt A x) : S20GeodesicOccupation A :=
  fun _J _c _e hJ _t ht => s20go_occupation_at hval hlen hJ ht (hsh _)

/-! ### The shell density at every point, almost surely -/

theorem s20go_cubicalRadius_eq (v : Space d) : cubicalRadius v = s20Rad v := rfl

/-- A small closed box about a point of the middle shell `1 ≤ |x| ≤ 2` lies in `K_{0,1}`. -/
theorem s20go_cbox_sub_capped {x : Space d} (hx1 : 1 ≤ cubicalRadius (x - 0))
    (hx2 : cubicalRadius (x - 0) ≤ 2) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 64) :
    cbox x R ⊆ cappedConstraint (0 : Space d) 1 := by
  intro y hy
  have hyx : cubicalRadius (y - x) ≤ R := by
    rw [s20go_cubicalRadius_eq]; exact (s20_mem_cbox_iff hR0).mp hy
  have h1 := S15.cubicalRadius_sub_le x y 0
  have h2 := S15.cubicalRadius_sub_le y x 0
  have h3 := S15.cubicalRadius_sub_comm x y
  refine ⟨?_, ?_⟩ <;> linarith

open Classical in
/-- **T08-GA's window count bounds the count of unconstrained annuli about `x`.** A window level
`j = -(M+2+i)` counted by `t08ga_density` (a vertex shell about some `z` within `64^j/2` of `x`,
at a site) gives, through `S15.cbox_subset_cbox_of_near`/`obox_subset_obox_of_near`, an all-arm
annulus about `x` with hole `cbox x 64^j` and outer box `obox x 64^{j+1}`, constrained to
`K_{0,1}`; the constraint is dropped by `s20go_allArm_univ`. -/
theorem s20go_window_le (A : ExtMetric (Space d)) {C : ℝ} {x : Space d}
    (hx1 : 1 ≤ cubicalRadius (x - 0)) (hx2 : cubicalRadius (x - 0) ≤ 2) (M : ℕ) :
    {j ∈ s08gaWin 1 M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite 1 z j → S08GAVertexShell A C 1 z j)}.ncard ≤
      ((Finset.range M).filter (fun i =>
        S15.AllArmAnnulus A (cbox x (1 / 64 ^ (M + 2 + i)))
          (obox x (64 * (1 / 64 ^ (M + 2 + i)))) univ univ C)).card := by
  set Pj : ℤ → Prop := fun j => ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
    (s08gaSite 1 z j → S08GAVertexShell A C 1 z j) with hPj
  have hset : {j ∈ s08gaWin 1 M | Pj j} =
      ↑(((Finset.range M).image fun i : ℕ => s08gaTop 1 M - (i : ℤ)).filter Pj) := by
    ext j
    simp only [s08gaWin, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset, Set.ncard_coe_finset, Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  obtain ⟨z, hz, hsh⟩ := hi.2
  have hreq : (64 : ℝ) ^ (s08gaTop 1 M - (i : ℤ)) = 1 / 64 ^ (M + 2 + i) := by
    rw [t08ga_top_one, show -(M : ℤ) - 2 - (i : ℤ) = -((M + 2 + i : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  have hrpos : (0 : ℝ) < 1 / 64 ^ (M + 2 + i) := by positivity
  have hrsmall : (1 : ℝ) / 64 ^ (M + 2 + i) ≤ 1 / 4096 := by
    have : (4096 : ℝ) ≤ 64 ^ (M + 2 + i) := by
      calc (4096 : ℝ) = 64 ^ 2 := by norm_num
        _ ≤ 64 ^ (M + 2 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) this
  rw [hreq] at hz
  have hsite : s08gaSite 1 z (s08gaTop 1 M - (i : ℤ)) := by
    have h1 := S15.cubicalRadius_sub_le x z 0
    have h2 := S15.cubicalRadius_sub_le z x 0
    have h3 := S15.cubicalRadius_sub_comm x z
    unfold s08gaSite
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hreq]
    linarith
  have hshell := (hsh hsite).1
  rw [hreq] at hshell
  have hA := S15.AllArmAnnulus.mono hshell (S15.cbox_subset_cbox_of_near hz)
    (S15.obox_subset_obox_of_near hz) le_rfl
  refine s20go_allArm_univ hA (HigherDimLFPP.DGZ.isOpen_obox x _)
    (s20go_cbox_sub_capped hx1 hx2 hrpos.le (by linarith)) ?_
  refine (closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x _)
    (HigherDimLFPP.DGZ.isClosed_cbox x _)).trans ?_
  exact s20go_cbox_sub_capped hx1 hx2 (by positivity) (by linarith)

open Assembly Interfaces S11 in
/-- **The shell density at every point of the middle shell, almost surely** (radius one): the
failure of T08-GA's window count at window `M` has probability `≤ Cc e^{-M}`
(`t08ga_density`), which is summable; Borel–Cantelli (`ae_eventually_notMem`, no measurability
needed) gives every window `M ≥ M₀(h)`. -/
theorem s20go_ae_shell_unit (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) :
    ∀ᵐ h ∂(i11Law p), ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) →
      cubicalRadius (x - 0) ≤ 2 → S20goShellAt (i11Metric E h) x := by
  obtain ⟨C, hC, Cc, hCc, hdens⟩ := t08ga_density (t08ga_localVertexShell p hQ)
  set s : ℕ → Set (Distribution p.d) := fun n => {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) 1,
      n + 2 ≤ 2 * {j ∈ s08gaWin 1 (n + 2) | ∃ z : Space p.d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell (i11Metric E h) C 1 z j)}.ncard} with hs
  have hsle : ∀ n : ℕ, i11Law p (s n) ≤ ENNReal.ofReal (Cc * Real.exp (-1) ^ n) := by
    intro n
    refine (hdens E hE hEpre (n + 2) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCc.le
    push_cast
    linarith
  have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1) < 1 := by have := t08ga_exp_neg_one_lt; linarith
  have hsum : Summable fun n : ℕ => Cc * Real.exp (-1) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htsum : ∑' n, i11Law p (s n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with h hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  intro x hx1 hx2
  refine ⟨C, hC, N + 2, fun M hM => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  have hn := hN n (by omega)
  simp only [hs, Set.mem_ofPred_eq, not_not] at hn
  have hxK : x ∈ cappedConstraint (0 : Space p.d) 1 := ⟨by linarith, by linarith⟩
  exact (hn x hxK).trans (Nat.mul_le_mul_left 2 (s20go_window_le (i11Metric E h) hx1 hx2 (n + 2)))

/-- **Translation of the per-point shell density**: if `A(x, y) = κ B(x - v, y - v)`, `κ > 0`,
shells of `B` about `x - v` are shells of `A` about `x` (`t18pdc3aSh_allArm_transport`). -/
theorem s20go_shellAt_translate {A B : ExtMetric (Space d)} {v : Space d} {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (x - v, y - v)) {x : Space d}
    (h : S20goShellAt B (x - v)) : S20goShellAt A x := by
  classical
  obtain ⟨C, hC, M₀, hd⟩ := h
  refine ⟨C, hC, M₀, fun M hM => (hd M hM).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))⟩
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  set ψ : Space d ≃ₜ Space d := Homeomorph.addRight (-v) with hψdef
  have hψ : ∀ y, ψ y = y - v := fun y => (sub_eq_add_neg y v).symm
  refine t18pdc3aSh_allArm_transport A B ψ hκ (fun x y => by rw [hψ, hψ]; exact hAB x y)
    (H' := cbox (x - v) (1 / 64 ^ (M + 2 + i)))
    (O' := obox (x - v) (64 * (1 / 64 ^ (M + 2 + i)))) (U' := univ) (K' := univ)
    (fun y hy => ?_) (fun y hy => ?_) (fun _ _ => mem_univ _) (fun _ => Iff.rfl) hi.2
  · intro k
    rw [hψ]
    simp only [PiLp.sub_apply, sub_sub_sub_cancel_right]
    exact hy k
  · intro k
    have := hy k
    rw [hψ] at this
    simpa only [PiLp.sub_apply, sub_sub_sub_cancel_right] using this

open Assembly Interfaces in
/-- **The shell density about the middle shell of every centre `v`, almost surely**: transport of
`s20go_ae_shell_unit` by the law-preserving shift `T_v` (`tl_map_shift`) and the canonical
translation identity `E_h(x+v, y+v) = e^{ξ h_1(v)} E_{T_v h}(x, y)` (`tl_canonical_shift`). -/
theorem s20go_ae_shell_shift (p : Parameters) {E : Rule p} (hE : Canonical p E) (v : Space p.d)
    (h0 : ∀ᵐ g ∂(i11Law p), ∀ y : Space p.d, 1 ≤ cubicalRadius (y - 0) →
      cubicalRadius (y - 0) ≤ 2 → S20goShellAt (i11Metric E g) y) :
    ∀ᵐ h ∂(i11Law p), ∀ x : Space p.d, 1 ≤ cubicalRadius (x - v) →
      cubicalRadius (x - v) ≤ 2 → S20goShellAt (i11Metric E h) x := by
  have h1 : ∀ᵐ h ∂(i11Law p), ∀ y : Space p.d, 1 ≤ cubicalRadius (y - 0) →
      cubicalRadius (y - 0) ≤ 2 → S20goShellAt (i11Metric E (tlShift v h)) y :=
    ae_of_ae_map (tl_measurable_shift v).aemeasurable (by rw [tl_map_shift p v]; exact h0)
  filter_upwards [h1, tl_canonical_shift p hE v] with h hsh hshift x hx1 hx2
  refine s20go_shellAt_translate (B := i11Metric E (tlShift v h)) (v := v)
    (Real.exp_pos (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v)) (fun x y => ?_)
    (hsh (x - v) (by rwa [sub_zero]) (by rwa [sub_zero]))
  have := hshift (x - v) (y - v)
  rw [sub_add_cancel, sub_add_cancel] at this
  exact this

open Assembly Interfaces in
/-- **The shell density at every point of space, almost surely**: the integer translates of the
middle shell cover `ℝ^d` (`v = ⌊x⌋ - 1` coordinatewise), and there are countably many. -/
theorem s20go_ae_shell_all (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) :
    ∀ᵐ h ∂(i11Law p), ∀ x : Space p.d, S20goShellAt (i11Metric E h) x := by
  have h0 := s20go_ae_shell_unit p hQ hE hEpre
  have hall : ∀ᵐ h ∂(i11Law p), ∀ w : Fin p.d → ℤ, ∀ x : Space p.d,
      1 ≤ cubicalRadius (x - WithLp.toLp 2 (fun i => (w i : ℝ))) →
      cubicalRadius (x - WithLp.toLp 2 (fun i => (w i : ℝ))) ≤ 2 →
        S20goShellAt (i11Metric E h) x :=
    ae_all_iff.mpr fun w => s20go_ae_shell_shift p hE _ h0
  filter_upwards [hall] with h hh x
  have hd : 0 < p.d := by have := p.dimension; omega
  have hcoord : ∀ i, (x - WithLp.toLp 2 (fun i => ((⌊x i⌋ - 1 : ℤ) : ℝ))) i =
      x i - ⌊x i⌋ + 1 := fun i => by
    simp only [PiLp.sub_apply]
    push_cast
    ring
  refine hh (fun i => ⌊x i⌋ - 1) x ?_ ?_
  · unfold cubicalRadius
    refine le_trans ?_ (norm_le_pi_norm _ ⟨0, hd⟩)
    rw [hcoord, Real.norm_eq_abs]
    have := Int.floor_le (x ⟨0, hd⟩)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · unfold cubicalRadius
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    rw [hcoord, Real.norm_eq_abs]
    have h1 := Int.floor_le (x i)
    have h2 := Int.lt_floor_add_one (x i)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-! ### The target -/

open Assembly Interfaces S11 in
/-- **`S20GeodesicOccupationInput` for every canonical PreStrong rule under `0 < Q p`**
(Lemma 13.13 / SV-15.13 for every finite canonical geodesic, almost surely), on the pinned law
`i11Law p` with `E = i11Metric E'`. Almost surely: Euclidean continuity of the identity
(Prop. 12.7, `I13CanonicalBoundedBallsInput_holdsA`), the length property (Def. 1.1(i)) and the
shell density at every point of space (`s20go_ae_shell_all`); then `s20go_occupation_of_shells`. -/
theorem s20GeodesicOccupationInput_holds (p : Parameters) (hQ : 0 < Q p) {E : Rule p}
    (hE : Canonical p E) (hEpre : PreStrong p E) :
    S20GeodesicOccupationInput (i11Law p) (i11Metric E) := by
  have H := S01.s09_xferS11InputsA_holds p hQ
    (S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ))
  have hcont : ∀ᵐ h ∂(i11Law p), Continuous (i11Metric E h).val := by
    filter_upwards [I13CanonicalBoundedBallsInput_holdsA H E hE] with h hh
    exact t08ga_continuous_val_of_mbb (E h) hh
  unfold S20GeodesicOccupationInput
  filter_upwards [s20go_ae_shell_all p hQ hE hEpre, hcont, i16_ae_isLength_of_preStrong hEpre]
    with h hsh hc hl
  exact s20go_occupation_of_shells hc hl hsh

open Assembly Interfaces in
/-- The same on any probability space carrying the field: if `g` has law `i11Law p`, then
`S20GeodesicOccupationInput P (fun ω => i11Metric E (g ω))`. -/
theorem s20GeodesicOccupationInput_holds_of_map (p : Parameters) (hQ : 0 < Q p) {E : Rule p}
    (hE : Canonical p E) (hEpre : PreStrong p E) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → Distribution p.d} (hg : AEMeasurable g P)
    (hlaw : P.map g = i11Law p) :
    S20GeodesicOccupationInput P (fun ω => i11Metric E (g ω)) := by
  unfold S20GeodesicOccupationInput
  exact ae_of_ae_map (p := fun h => S20GeodesicOccupation (i11Metric E h)) hg
    (by rw [hlaw]; exact s20GeodesicOccupationInput_holds p hQ hE hEpre)

end PositiveQMetric

#print axioms PositiveQMetric.s20go_allArm_univ
#print axioms PositiveQMetric.s20go_power
#print axioms PositiveQMetric.s20go_occupation_of_shells
#print axioms PositiveQMetric.s20go_ae_shell_unit
#print axioms PositiveQMetric.s20go_ae_shell_all
#print axioms PositiveQMetric.s20GeodesicOccupationInput_holds
#print axioms PositiveQMetric.s20GeodesicOccupationInput_holds_of_map
