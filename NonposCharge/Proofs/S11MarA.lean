import NonposCharge.Proofs.S09StaMark
import NonposCharge.Proofs.S11FinA
import NonposCharge.Proofs.S09Loc

/-!
# Lemma 11.4 (`lem:marks`), first part: marks for fixed metrics

`HasMark D E U` does not change if both metrics get the same weight (`hasMark_weylMet_iff`) or the same change of coordinates (`hasMark_affMet_iff`). For locally regular metrics and open `U` it means
`E(·,·;F) < D(·,·;F)` somewhere, for one of the countably many polycubes `F ⊂ U` (`hasMark_iff`); this gives a Borel set of pairs, `markSet U`. If `D ≠ E` and `E ≤ D`, then a cube `z + C°_1`, `z ∈ ℤ^d`, contains a mark.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem HasMark_mono {D E : ExtMetric (Space d)} {U U' : Set (Space d)} (hU : U ⊆ U') (h : HasMark D E U) : HasMark D E U' := by
  obtain ⟨J, a, b, h1, h2, h3, h4⟩ := h
  exact ⟨J, a, b, h1, h2.mono_right hU, h3, h4⟩

/-! ### No marks: the length for `D` is at most the length for `E` -/

theorem len_le_of_noMark {D E : ExtMetric (Space d)} {U : Set (Space d)} (h : ¬ HasMark D E U) {P : ℝ → Space d} {a b : ℝ}
    (hP : E.IsCurve P a b) (hPU : MapsTo P (Icc a b) U) (hfin : E.len P a b ≠ ∞) {s s' : ℝ} (h1 : a ≤ s) (h2 : s ≤ s') (h3 : s' ≤ b) :
    D.len P s s' ≤ E.len P s s' := by
  have hsub := Icc_subset_Icc h1 h3
  have hm : E.len P s s' ≤ E.len P a b := eVariationOn.mono _ hsub
  by_contra! hlt
  exact h ⟨P, s, s', ⟨h2, hP.2.mono hsub⟩, hPU.mono_left hsub, hm.trans_lt hfin.lt_top, hlt⟩

/-- Without marks a path with `E`-speed at most 1 has `D`-speed at most 1. -/
theorem lip_of_noMark {D E : ExtMetric (Space d)} {U : Set (Space d)} (h : ¬ HasMark D E U) {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hP : LipschitzOnWith 1 (E.pt ∘ P) (Icc a b)) (hPU : MapsTo P (Icc a b) U) : LipschitzOnWith 1 (D.pt ∘ P) (Icc a b) := by
  have hc : E.IsCurve P a b := ⟨hab, hP.continuousOn⟩
  have hfin : E.len P a b ≠ ∞ := ((len_le_of_lip hP).trans_lt ENNReal.ofReal_lt_top).ne
  have key : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → D (P s, P s') ≤ ENNReal.ofReal (s' - s) := fun s hs s' hs' hss =>
    (D.le_len P hss).trans ((len_le_of_noMark h hc hPU hfin hs.1 hss hs'.2).trans
      (len_le_of_lip (hP.mono (Icc_subset_Icc hs.1 hs'.2))))
  refine lip_iff.2 fun s hs s' hs' => ?_
  rcases le_total s s' with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s hs s' hs' h
  · rw [D.comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s' hs' s hs h

/-! ### Weights -/

theorem weightedLen_mono {D E : ExtMetric (Space d)} (w : Space d → ℝ) {P : ℝ → Space d} {a b : ℝ}
    (h : ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b → D.len P s s' ≤ E.len P s s') : D.weightedLen w P a b ≤ E.weightedLen w P a b := by
  refine partitionSup_le fun p => le_trans ?_ (le_partitionSup p)
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h1, h2, h3⟩ := p.step (Finset.mem_range.1 hi)
  exact mul_le_mul' le_rfl (h _ _ h1 h2 h3)

theorem hasMark_of_weylMet {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {w : Space d → ℝ}
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) {U : Set (Space d)} (h : HasMark (weylMet D w) (weylMet E w) U) : HasMark D E U := by
  by_contra hno
  obtain ⟨J, a, b, hJ, hJU, hfin, hlt⟩ := h
  obtain ⟨hJE, hfE⟩ := (weylMet_curve_iff hE hw hpos J a b).1 ⟨hJ, hfin.ne⟩
  obtain ⟨Q, σ, hQ, hmono, him, heq, hlen⟩ := exists_length_param E hJE hfE
  set e := (E.len J a b).toReal
  have he : 0 ≤ e := hQ.1
  have hQU : MapsTo Q (Icc 0 e) U := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := him.ge hr
    have h : J t = Q (σ t) := heq ht
    rw [← h]; exact hJU ht
  have hre : ∀ X : ExtMetric (Space d), X.len J a b = X.len Q 0 e := fun X => by
    change eVariationOn (X.pt ∘ J) (Icc a b) = eVariationOn (X.pt ∘ Q) (Icc 0 e)
    have h2 : EqOn (X.pt ∘ J) ((X.pt ∘ Q) ∘ σ) (Icc a b) := fun t ht => congrArg X.pt (heq ht)
    rw [eVariationOn.eq_of_eqOn h2, eVariationOn.comp_eq_of_monotoneOn _ σ hmono, him]
  have hlipE : LipschitzOnWith 1 (E.pt ∘ Q) (Icc 0 e) := by
    have key : ∀ s ∈ Icc 0 e, ∀ s' ∈ Icc 0 e, s ≤ s' → E (Q s, Q s') ≤ ENNReal.ofReal (s' - s) := fun s hs s' hs' hss =>
      (E.le_len Q hss).trans (hlen s s' hs.1 hss hs'.2).le
    refine lip_iff.2 fun s hs s' hs' => ?_
    rcases le_total s s' with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s hs s' hs' h
    · rw [E.comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s' hs' s hs h
  have hlipD := lip_of_noMark hno he hlipE hQU
  have hfQ : E.len Q 0 e ≠ ∞ := by rw [← hre]; exact hfE
  rw [hre, hre, weylMet_eq (hw.comp hD.continuous_val) hpos, weylMet_eq (hw.comp hE.continuous_val) hpos,
    D.len_weighted w _ hpos hlipD.continuousOn, E.len_weighted w _ hpos hlipE.continuousOn] at hlt
  exact absurd hlt (not_lt.2 (weightedLen_mono w fun s s' h1 h2 h3 => len_le_of_noMark hno hQ hQU hfQ h1 h2 h3))

theorem weylMet_one {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : weylMet D (fun _ => 1) = D := by
  refine ExtMetric.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  rw [hD.weylMet_apply continuous_const (fun _ => one_pos), weyl_const D hD.isLength one_pos, ENNReal.ofReal_one, one_mul]

theorem hasMark_weylMet_iff {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {w : Space d → ℝ}
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) (U : Set (Space d)) : HasMark (weylMet D w) (weylMet E w) U ↔ HasMark D E U := by
  refine ⟨hasMark_of_weylMet hD hE hw hpos, fun h => ?_⟩
  have hw' : Continuous fun x => (w x)⁻¹ := hw.inv₀ fun x => (hpos x).ne'
  have hpos' : ∀ x, 0 < (w x)⁻¹ := fun x => inv_pos.2 (hpos x)
  have hinv : ∀ {X : ExtMetric (Space d)}, IsLocallyRegular X → weylMet (weylMet X w) (fun x => (w x)⁻¹) = X := fun {X} hX => by
    rw [weylMet_weylMet hX hw hpos hw' hpos']
    simp only [inv_mul_cancel₀ (hpos _).ne']
    exact weylMet_one hX
  refine hasMark_of_weylMet (weylMet_isLocallyRegular hD hw hpos) (weylMet_isLocallyRegular hE hw hpos) hw' hpos' ?_
  rwa [hinv hD, hinv hE]

/-! ### Changes of coordinates -/

theorem isCurve_of_affMet {c r : PosReal} {z : Space d} {D : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}
    (h : (affMet c r z D).IsCurve P a b) : D.IsCurve (affE r z ∘ P) a b := by
  refine ⟨h.1, ?_⟩
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  let e : (affMet c r z D).Space → D.Space := affE r z
  have he : LipschitzWith (c : ℝ).toNNReal⁻¹ e := fun x y => by
    have h1 : ∀ x y : Space d, D (affE r z x, affE r z y) ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * D (affE r z x, affE r z y)) :=
      fun x y => by rw [ENNReal.inv_mul_cancel_left hc ENNReal.ofReal_ne_top]
    have h2 : (((c : ℝ).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ := ENNReal.coe_inv (Real.toNNReal_pos.2 c.2).ne'
    rw [h2]
    exact h1 x y
  exact he.continuous.comp_continuousOn h.2

theorem hasMark_affMet_iff (c r : PosReal) (z : Space d) (D E : ExtMetric (Space d)) (U : Set (Space d)) :
    HasMark (affMet c r z D) (affMet c r z E) U ↔ HasMark D E (affE r z '' U) := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  constructor
  · rintro ⟨J, a, b, hJ, hJU, hfin, hlt⟩
    rw [affMet_len] at hfin
    rw [affMet_len, affMet_len] at hlt
    refine ⟨affE r z ∘ J, a, b, isCurve_of_affMet hJ, fun t ht => mem_image_of_mem _ (hJU ht), ?_,
      (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).1 hlt⟩
    by_contra hn
    rw [not_lt_top_iff.1 hn, ENNReal.mul_top hc] at hfin
    exact hfin.false
  · rintro ⟨J, a, b, hJ, hJU, hfin, hlt⟩
    have hJ' : affE r z ∘ ((affE r z).symm ∘ J) = J := funext fun t => (affE r z).apply_symm_apply (J t)
    refine ⟨(affE r z).symm ∘ J, a, b, affMet_isCurve (by rwa [hJ']), fun t ht => ?_, ?_, ?_⟩
    · obtain ⟨x, hx, hxt⟩ := hJU ht
      rw [Function.comp_apply, ← hxt, Equiv.symm_apply_apply]; exact hx
    · rw [affMet_len, hJ']; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    · rw [affMet_len, affMet_len, hJ']; exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).2 hlt

/-! ### Marks and the internal metrics of polycubes -/

/-- The pairs `(D,E)` with `E(·,·;F) < D(·,·;F)` somewhere, for a polycube `F ⊂ U`. -/
def markSet (U : Set (Space d)) : Set (ExtMetric (Space d) × ExtMetric (Space d)) :=
  {q | ∃ F : Polycube d, (F : Set (Space d)) ⊆ U ∧ ¬ ∀ x, q.1.fam F x ≤ q.2.fam F x}

theorem hasMark_iff {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {U : Set (Space d)} (hU : IsOpen U) :
    HasMark D E U ↔ (D, E) ∈ markSet U := by
  constructor
  · intro h
    obtain ⟨Q, s, s', hss, hQ, hQU, hQlen, hlt⟩ := exists_mark_pair h
    have hQc := isCurve_continuousOn hE hQ
    obtain ⟨F, hVF, hFU, -⟩ := exists_polycube (isCompact_Icc.image_of_continuousOn hQc) ((isConnected_Icc hss).image Q hQc) hU
      (image_subset_iff.2 hQU)
    have hQF : MapsTo Q (Icc s s') (F : Set (Space d)) := fun t ht => interior_subset (hVF ⟨t, ht, rfl⟩)
    refine ⟨F, hFU, fun hle => ?_⟩
    have h1 := hle (⟨Q s, hQF (left_mem_Icc.2 hss)⟩, ⟨Q s', hQF (right_mem_Icc.2 hss)⟩)
    simp only [hD.fam_apply, hE.fam_apply] at h1
    have h2 : D (Q s, Q s') ≤ intDist D F (Q s) (Q s') := edist_le_internalEDist _ (D.pt (Q s)) (D.pt (Q s'))
    have h3 := intDist_le_len hQ hQF
    rw [hQlen] at h3
    exact absurd (hlt.trans_le (h2.trans (h1.trans h3))) (lt_irrefl _)
  · rintro ⟨F, hFU, hF⟩
    simp only [hD.fam_apply, hE.fam_apply, not_forall, not_le] at hF
    obtain ⟨p, hp⟩ := hF
    obtain ⟨l, P, hl, hPF, hP0, hPl, hlc, hPlip⟩ := exists_unit_path hp
    refine HasMark_mono hFU ?_
    by_contra hno
    have hlip := lip_iff.2 hPlip
    have h1 := lip_of_noMark hno hl hlip hPF
    have h2 := intDist_le_len (D := D) (P := P) ⟨hl, h1.continuousOn⟩ hPF
    rw [hP0, hPl] at h2
    have h3 := h2.trans (len_le_of_lip h1)
    rw [sub_zero] at h3
    exact absurd (h3.trans_lt hlc) (lt_irrefl _)

/-- The relation `f ≤ g` is closed in `LSC(F) × LSC(F)`. -/
theorem isClosed_le_lscOn (F : Closeds (Space d)) : IsClosed {q : LSCOn F × LSCOn F | ∀ x, q.1 x ≤ q.2 x} := by
  have := (lscOn_compact_metrizable F).2
  refine IsSeqClosed.isClosed fun u q hu hlim x => ?_
  obtain ⟨-, h2⟩ := (lscOn_tendsto_iff F _ _).1 ((continuous_snd.tendsto q).comp hlim)
  obtain ⟨h1, -⟩ := (lscOn_tendsto_iff F _ _).1 ((continuous_fst.tendsto q).comp hlim)
  obtain ⟨p, hp, hpl⟩ := h2 x
  refine (h1 p x hp).trans ?_
  rw [← hpl.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => hu n (p n))

theorem measurableSet_le_lscOn (F : Closeds (Space d)) : MeasurableSet {q : LSCOn F × LSCOn F | ∀ x, q.1 x ≤ q.2 x} := by
  have := (lscOn_compact_metrizable F).1
  have := (lscOn_compact_metrizable F).2
  let _ := metrizableSpaceMetric (LSCOn F)
  exact (isClosed_le_lscOn F).measurableSet

/-- `(f,g) ∈ markSet U` is an event for every `σ`-algebra which contains the internal metrics of `f` and `g` for the polycubes `F ⊂ U`. -/
theorem measurableSet_mark {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ExtMetric (Space d)} {U : Set (Space d)}
    (hf : ∀ F : Polycube d, (F : Set (Space d)) ⊆ U → Measurable fun p => (f p).fam F)
    (hg : ∀ F : Polycube d, (F : Set (Space d)) ⊆ U → Measurable fun p => (g p).fam F) : MeasurableSet {p | (f p, g p) ∈ markSet U} := by
  have h : {p | (f p, g p) ∈ markSet U} = ⋃ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U),
      (fun p => ((f p).fam F, (g p).fam F)) ⁻¹' {q | ∀ x, q.1 x ≤ q.2 x}ᶜ := by
    ext q; simp [markSet]
  rw [h]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun hF =>
    (measurableSet_le_lscOn F.1).compl.preimage ((hf F hF).prodMk (hg F hF))

theorem measurableSet_markSet (U : Set (Space d)) : MeasurableSet (markSet U) :=
  measurableSet_mark (f := Prod.fst) (g := Prod.snd) (fun F _ => (measurable_pi_apply F).comp (measurable_fam.comp measurable_fst))
    fun F _ => (measurable_pi_apply F).comp (measurable_fam.comp measurable_snd)

/-! ### Different metrics have a mark in a unit cube -/

theorem exists_mark_cube {D E : ExtMetric (Space d)} (hE : IsLocallyRegular E) (h : HasMark D E univ) :
    ∃ z : Zd d, HasMark D E (obox (latPt 1 z) 1) := by
  by_contra! hno
  obtain ⟨J, a, b, hJ, -, hfin, hlt⟩ := h
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (isCurve_continuousOn hE hJ))
    (1 / 2) (by norm_num)
  obtain ⟨N, hN, hNδ⟩ := exists_uniform_fine hJ.1 hδ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set u : ℕ → ℝ := fun k => a + k * ((b - a) / N) with hu
  have hs : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hJ.1) hN0.le
  have hmono : Monotone u := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [hu]; gcongr
  have hu0 : u 0 = a := by simp [hu]
  have huN : u N = b := by simp only [hu]; field_simp; ring
  have hstep : ∀ k, u (k + 1) = u k + (b - a) / N := fun k => by simp only [hu]; push_cast; ring
  have hsum : ∀ X : ExtMetric (Space d), ∑ i ∈ Finset.range N, X.len J (u i) (u (i + 1)) = X.len J a b := fun X => by
    have h := sum_curveLength_eq (X.pt ∘ J) hmono N
    rw [hu0, huN] at h; exact h
  refine absurd hlt (not_lt.2 ?_)
  rw [← hsum D, ← hsum E]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have h1 : a ≤ u k := hu0 ▸ hmono (Nat.zero_le k)
  have h2 : u (k + 1) ≤ b := huN ▸ hmono (Nat.succ_le_of_lt hk')
  have h3 : u k ≤ u (k + 1) := hmono (Nat.le_succ k)
  have hsub := Icc_subset_Icc h1 h2
  have hm : E.len J (u k) (u (k + 1)) ≤ E.len J a b := eVariationOn.mono _ hsub
  refine len_le_of_noMark (hno fun i => round (J (u k) i)) ⟨h3, hJ.2.mono hsub⟩ (fun t ht i => ?_) (hm.trans_lt hfin).ne le_rfl h3 le_rfl
  have hd := hunif t (hsub ht) (u k) (hsub (left_mem_Icc.2 h3)) (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    have := ht.2; rw [hstep] at this; linarith)
  rw [dist_eq_norm] at hd
  have h4 := PiLp.norm_apply_le (J t - J (u k)) i
  simp only [Real.norm_eq_abs, PiLp.sub_apply] at h4
  have h5 := abs_sub_round (J (u k) i)
  rw [HigherDimLFPP.DGZ.latPt_apply, one_mul]
  have h6 := abs_sub_le (J t i) (J (u k) i) (round (J (u k) i))
  linarith

theorem hasMark_univ {D E : ExtMetric (Space d)} (hE : IsLocallyRegular E) (hle : ∀ x y, E (x, y) ≤ D (x, y)) (hne : D ≠ E) :
    HasMark D E univ := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, E (x, y) < D (x, y) := by
    by_contra! h
    exact hne (ExtMetric.ext fun p => le_antisymm (h p.1 p.2) (hle p.1 p.2))
  have h1 : intDist E univ x y = E (x, y) := by
    have hi : E.pt '' univ = univ := image_id _
    rw [intDist, hi]; exact hE.isLength x y
  rw [← h1] at hxy
  obtain ⟨l, P, hl, hPU, hP0, hPl, hlc, hPlip⟩ := exists_unit_path hxy
  have hlip := lip_iff.2 hPlip
  have h2 := len_le_of_lip hlip
  rw [sub_zero] at h2
  refine ⟨P, 0, l, ⟨hl, hlip.continuousOn⟩, hPU, h2.trans_lt ENNReal.ofReal_lt_top, (h2.trans_lt hlc).trans_le ?_⟩
  have h3 := D.le_len P hl
  rwa [hP0, hPl] at h3

end NonposCharge.Proofs
