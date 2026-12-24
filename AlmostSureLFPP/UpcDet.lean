import AlmostSureLFPP.UpcPair
import AlmostSureLFPP.CncMain
import AlmostSureLFPP.AtmLimit
import AlmostSureLFPP.LczRec
import AlmostSureLFPP.LocMain

/-!
# C4: the added micro-noise costs at most the factor `2e^{ψ²σ²/2}`

`star`: for a fixed realization of the comparison family (setting `Lim`), if `(e^{ψg}·D)(x,y) < c`, then with probability `→ 1` for the noise there are points near `x`, `y` with distance `< 2e^{ψ²σ²/2} c` for `φ_n + V(r_n ·) + g`. The path is near-minimal between two cubes; J11(b) says that it has no micro-atoms, and J10 bounds its length.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (lfppLen IsPiecewiseC1Path fieldLfppMetric)
open AlmostSureLFPP.Skel AlmostSureLFPP.Lcz
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

/-- a curve of `pathMet` in an open cube bounds the infimum over piecewise `C¹` paths -/
theorem wsd_le_len (ψ : ℝ) (φ : C(Space d, ℝ)) {U A B : Set (Space d)} (hU : IsOpen U) {P : ℝ → Space d} {a b : ℝ} (hP : (pathMet ψ φ).IsCurve P a b) (hPU : MapsTo P (Icc a b) U) (ha : P a ∈ A) (hb : P b ∈ B) :
    weightedSetDistanceIn ψ φ U A B ≤ (pathMet ψ φ).len P a b := by
  refine (weightedSetDistanceIn_le ψ φ ha hb).trans ?_
  rw [weightedDistanceIn_eq_internal ψ φ hU, Atm.pathMet_len_eq]
  exact (fieldLfppMetric ψ φ).internal_le_len hP.1 ((pathMet_isCurve_iff ψ φ P a b).1 hP).2 hPU

theorem wsd_lt_top (ψ : ℝ) (φ : C(Space d, ℝ)) {U A B : Set (Space d)} (hU : Convex ℝ U) (hA : A ⊆ U) (hB : B ⊆ U) (hA' : A.Nonempty) (hB' : B.Nonempty) : weightedSetDistanceIn ψ φ U A B < ∞ := by
  rw [weightedSetDistanceIn_eq_ofReal ψ φ.continuous hA' hB' fun x hx y hy => HigherDimLFPP.PcwJoined.of_convex hU (hA hx) (hB hy)]
  exact ENNReal.ofReal_lt_top

/-- near-minimal paths -/
theorem exists_near_min {ψ : ℝ} {φ : C(Space d, ℝ)} {U A B : Set (Space d)} {c : ℝ≥0∞} (h : weightedSetDistanceIn ψ φ U A B < c) :
    ∃ (Q : ℝ → Space d) (x y : Space d), x ∈ A ∧ y ∈ B ∧ IsPiecewiseC1Path Q x y ∧ MapsTo Q (Icc 0 1) U ∧ lfppLen ψ φ Q ≤ c := by
  obtain ⟨⟨x, y⟩, h1⟩ := iInf_lt_iff.1 h
  obtain ⟨Q, h2⟩ := iInf_lt_iff.1 h1
  exact ⟨Q.1, x.1, y.1, x.2, y.2, Q.2.1, Q.2.2, h2.le⟩

/-- distances between two cubes inside a big cube, as a function of the half side of the small ones -/
def mq (D : ExtMetric (Space d)) (R : ℝ) (x y : Space d) (s : ℝ) : ℝ≥0∞ := intSetDist D (cbox 0 (R + s)) (cbox x s) (cbox y s)

theorem cle {x : Space d} {r s : ℝ} (h : r ≤ s) : cbox x r ⊆ cbox x s := fun _ hy i => (hy i).trans h

theorem intSetDist_le {D : ExtMetric (Space d)} {U A B : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b) (hPU : MapsTo P (Icc a b) U) (ha : P a ∈ A) (hb : P b ∈ B) : intSetDist D U A B ≤ D.len P a b :=
  (iInf₂_le (P a) ha).trans ((iInf₂_le (P b) hb).trans (NonposCharge.intDist_le_len hP hPU))

theorem mq_anti (D : ExtMetric (Space d)) (R : ℝ) (x y : Space d) : Antitone (mq D R x y) := fun s t hst => by
  refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
  exact (iInf₂_le p (cle hst hp)).trans ((iInf₂_le q (cle hst hq)).trans (Bind.intDist_anti D (cle (by linarith)) p q))

/-- a radius at which `mq` is continuous -/
theorem exists_cont (D : ExtMetric (Space d)) (R : ℝ) (x y : Space d) {r : ℝ} (hr : 0 < r) : ∃ s, 0 < s ∧ s < r ∧ ContinuousAt (mq D R x y) s := by
  obtain ⟨s, h1, h2⟩ := ((mq_anti D R x y).countable_not_continuousAt.dense_compl ℝ).inter_open_nonempty (Ioo 0 r) isOpen_Ioo (nonempty_Ioo.2 hr)
  exact ⟨s, h1.1, h1.2, not_not.1 h2⟩

theorem cbox_add_sub {x z : Space d} {p : Space d} {a b c : ℝ} (h : z ∈ cbox x a) (h' : p ∈ cbox z b) (hc : a + b ≤ c) : p ∈ cbox x c := cle (by linarith) (Bind.cbox_trans h' h)

/-- the path metrics between the cubes are not much larger than the limit metric -/
theorem limsup_le (hd : 2 ≤ d) {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ 1 f D φ) (R : ℝ) (x y : Space d) {s : ℝ} (hs : 0 < s) (hc : ContinuousAt (mq D.toExtMetric R x y) s) (hfin : mq D.toExtMetric R x y s < ∞) :
    limsup (fun n => weightedSetDistanceIn ψ (φ n) (cbox 0 (R + s)) (cbox x s) (cbox y s)) atTop ≤ mq D.toExtMetric R x y s := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  have h1 : ∀ᶠ t in 𝓝 s, mq D.toExtMetric R x y t < mq D.toExtMetric R x y s + ENNReal.ofReal (η / 2) := hc.eventually (gt_mem_nhds (ENNReal.lt_add_right hfin.ne hη2.ne'))
  obtain ⟨t, ht, ht0, hts⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hs) : ∀ᶠ t in 𝓝[<] s, _ ∧ t ∈ Ioo 0 s).exists
  generalize hM : mq D.toExtMetric R x y s = M at ht hfin ⊢
  simp only [mq, intSetDist, iInf_lt_iff] at ht
  obtain ⟨p, hp, q, hq, h3⟩ := ht
  obtain ⟨l, P, hl, hPU, rfl, rfl, hlc, hlip⟩ := exists_unit_path h3
  have hl1 := lip_iff.2 hlip
  have hlen : D.toExtMetric.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hl1
  have hP : FinCurve D.toExtMetric univ P 0 l := ⟨⟨hl, hl1.continuousOn⟩, (hlen.trans_lt ENNReal.ofReal_lt_top).ne, mapsTo_univ _ _⟩
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Loc.main_a d hd ψ 1 f D φ h P 0 l ((s - t) / 2) (η / 2) (by linarith) (by positivity) hP] with n ⟨P', a', b', hP', ha, hb, htr, hlen'⟩
  have hm : MapsTo P' (Icc a' b') (obox 0 (R + s)) := fun u hu i => by
    obtain ⟨z, ⟨v, hv, rfl⟩, hz'⟩ := htr (mem_image_of_mem P' hu)
    have h1 := cbox_add_sub (hPU hv) hz' le_rfl i
    linarith
  refine ((weightedSetDistanceIn_anti ψ _ (fun z hz i => (hz i).le) Subset.rfl Subset.rfl).trans (wsd_le_len ψ (φ n) (HigherDimLFPP.DGZ.isOpen_obox 0 (R + s)) hP' hm (cbox_add_sub hp ha (by linarith)) (cbox_add_sub hq hb (by linarith)))).trans (hlen'.trans ?_)
  rw [ENNReal.ofReal_one, one_mul]
  refine (add_le_add (hlen.trans hlc.le) le_rfl).trans ?_
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]

/-- the convergence at the direction `f i` -/
theorem epi_dir {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D D' : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ 1 f D φ) {i : ℕ} (hD' : D'.toExtMetric = W ψ D.toExtMetric (f i)) :
    Assembly.EpiConverges (fun n p => weightedDistanceIn ψ (φ n + f i) univ p.1 p.2) D' := by
  obtain ⟨E, h1, h2⟩ := h.lim
  have h3 := (lsc_tendsto_iff _ _).1 (h1 i)
  have e : ∀ p, E i p = D' p := fun p => by
    have := h2 i p
    rw [inv_one, ENNReal.ofReal_one, one_mul] at this
    have h4 : D' p = W ψ D.toExtMetric (f i) p := congrArg (fun X : ExtMetric (Space d) => X p) hD'
    rw [h4, W_apply D (reg h)]; exact le_antisymm this.2 this.1
  have e' : ∀ n p, weightedDistanceIn ψ (φ n + f i) univ p.1 p.2 = pLSC ψ (φ n + f i) p := fun n p => (pathMet_apply ψ (φ n + f i) p.1 p.2).symm
  refine ⟨fun z p hz => ?_, fun p => ?_⟩
  · rw [← e]; simp only [e']; exact h3.1 z p hz
  · rw [← e]; simp only [e']; exact h3.2 p

theorem lfppLen_le_mul {ψ : ℝ} (hψ : 0 < ψ) {φ φ' : Space d → ℝ} {η : ℝ} {Q : ℝ → Space d} (h : ∀ t ∈ Icc (0 : ℝ) 1, φ' (Q t) ≤ φ (Q t) + η) : lfppLen ψ φ' Q ≤ ENNReal.ofReal (Real.exp (ψ * η)) * lfppLen ψ φ Q := by
  unfold HigherDimLQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  have := mul_le_mul_of_nonneg_left (h t ht) hψ.le
  linarith

theorem pathMet_le_lfppLen {ψ : ℝ} {φ : C(Space d, ℝ)} {Q : ℝ → Space d} {x y : Space d} (hQ : IsPiecewiseC1Path Q x y) : pathMet ψ φ (x, y) ≤ lfppLen ψ φ Q := by
  rw [pathMet_apply]
  exact iInf_le (fun P : {P : ℝ → Space d // IsPiecewiseC1Path P x y ∧ MapsTo P (Icc 0 1) univ} => lfppLen ψ φ P.1) ⟨Q, hQ, mapsTo_univ _ _⟩

/-- **the micro-noise costs at most the factor `2e^{ψ²σ²/2}`** -/
theorem star (hd : 2 ≤ d) {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ 1 f D φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → C(Space d, ℝ)} {σ : ℝ} (hV : Micro P V σ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (g₀ : C(Space d, ℝ)) {x y : Space d} {c : ℝ≥0∞} (hc : W ψ D.toExtMetric g₀ (x, y) < c) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n => P {ω | ¬ ∃ x' ∈ cbox x ρ, ∃ y' ∈ cbox y ρ, pathMet ψ (φ n + dil (r n) (V ω) + g₀) (x', y') < ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) * c}) atTop (𝓝 0) := by
  have hψ := h.pos
  have hD := reg h
  have hE := W_reg (ψ := ψ) hD g₀
  rw [← hE.isLength x y] at hc
  obtain ⟨l, G, hl, -, rfl, rfl, hlc, hlip⟩ := exists_unit_path (U := univ) (D := W ψ D.toExtMetric g₀) (c := c) (by
    rw [NonposCharge.intDist, show (W ψ D.toExtMetric g₀).pt '' univ = univ from image_univ_of_surjective fun z => ⟨(W ψ D.toExtMetric g₀).val z, rfl⟩]; exact hc)
  obtain ⟨c', hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlc |>.imp fun c' h => (⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl).1 h.2.1, h.2.2⟩ : l < c' ∧ ENNReal.ofReal c' < c)
  have hl1 := lip_iff.2 hlip
  have hlen : (W ψ D.toExtMetric g₀).len G 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hl1
  have hG : (W ψ D.toExtMetric g₀).IsCurve G 0 l := ⟨hl, hl1.continuousOn⟩
  obtain ⟨R, hR0, hR⟩ := subset_cbox (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hE hG))
  have hGR : FinCurve (W ψ D.toExtMetric g₀) (cbox 0 (R + ρ)) G 0 l := ⟨hG, (hlen.trans_lt ENNReal.ofReal_lt_top).ne, fun t ht i => (hR (mem_image_of_mem G ht) i).trans (by linarith)⟩
  obtain ⟨η, hη, hηc⟩ := exists_eta (ψ := ψ) hc1
  obtain ⟨i, hi⟩ := h.dir g₀ (R + ρ) η hη
  obtain ⟨D', hD', h'⟩ := shift h i
  obtain ⟨k1, k2⟩ := len_change hψ hD g₀ (f i) hGR fun z hz => (abs_le.1 (hi z hz)).2
  rw [← hD'] at k1 k2
  obtain ⟨s, hs, hsρ, hcs⟩ := exists_cont D'.toExtMetric R (G 0) (G l) hρ
  set c₁ : ℝ := Real.exp (ψ * η) * l + η with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have m0 : ∀ t ∈ Icc 0 l, G t ∈ cbox 0 R := fun t ht => hR (mem_image_of_mem G ht)
  have hm : mq D'.toExtMetric R (G 0) (G l) s < ENNReal.ofReal c₁ := by
    refine (intSetDist_le k1.curve (fun t ht => cle (by linarith) (m0 t ht)) (Bind.self_mem_cbox _ hs.le) (Bind.self_mem_cbox _ hs.le)).trans_lt ?_
    refine (k2.trans (mul_le_mul' le_rfl hlen)).trans_lt ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (ENNReal.ofReal_lt_ofReal_iff hc₁0).2 (by linarith)
  have hlim := limsup_le hd h' R (G 0) (G l) hs hcs (hm.trans ENNReal.ofReal_lt_top)
  set K : Set (Space d) := cbox 0 (R + s)
  have hA : cbox (G 0) s ⊆ K := fun p hp => cbox_add_sub (m0 0 ⟨le_rfl, hl⟩) hp le_rfl
  have hB : cbox (G l) s ⊆ K := fun p hp => cbox_add_sub (m0 l ⟨hl, le_rfl⟩) hp le_rfl
  let w : ℕ → ℝ≥0∞ := fun n => weightedSetDistanceIn ψ (φ n + f i) K (cbox (G 0) s) (cbox (G l) s)
  have hwt : ∀ n, w n < ∞ := fun n => wsd_lt_top ψ _ (PositiveQMetric.convex_cbox' _ _) hA hB ⟨_, Bind.self_mem_cbox _ hs.le⟩ ⟨_, Bind.self_mem_cbox _ hs.le⟩
  let δ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ0 : ∀ n, 0 < δ n := fun n => ENNReal.ofReal_pos.2 (by positivity)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  choose Q a b ha hb hQ hQK hQl using fun n => exists_near_min (ENNReal.lt_add_right (hwt n).ne (hδ0 n).ne')
  have hatom := Atm.main_b d ψ hψ (fun n => φ n + f i) D' (epi_dir h hD') (R + s) _ _ (HigherDimLFPP.Osc.isCompact_box _ _) (HigherDimLFPP.Osc.isCompact_box _ _) hA hB (hm.trans ENNReal.ofReal_lt_top) hlim Q a b δ
    (fun n => ⟨ha n, hb n, hQ n, hQK n, hQl n⟩) hδ
  have hQlen : ∀ᶠ n in atTop, lfppLen ψ (φ n + f i) (Q n) ≤ ENNReal.ofReal c₁ := by
    obtain ⟨c₂, h1, h2⟩ := exists_between hm
    have h3 : ∀ᶠ n in atTop, w n < c₂ := eventually_lt_of_limsup_lt (hlim.trans_lt h1)
    have h4 : Tendsto (fun n => c₂ + δ n) atTop (𝓝 c₂) := by simpa using hδ.const_add c₂
    filter_upwards [h3, h4.eventually (gt_mem_nhds h2)] with n h5 h6
    exact (hQl n).trans ((add_le_add h5.le le_rfl).trans h6.le)
  obtain ⟨C, hC, H⟩ := Cnc.main_path ψ σ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨γ, hγ, hγε⟩ : ∃ γ : ℝ, 0 < γ ∧ ENNReal.ofReal (C * (γ + γ)) ≤ ε := by
    have h1 : Tendsto (fun γ : ℝ => ENNReal.ofReal (C * (γ + γ))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun γ : ℝ => ENNReal.ofReal (C * (γ + γ)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨γ, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 ε hε).and self_mem_nhdsWithin).exists
    exact ⟨γ, h3, h2⟩
  obtain ⟨A, hA0, hdec⟩ := hV.decay γ hγ
  have he : Tendsto (fun n => A / r n) atTop (𝓝 0) := hr.const_div_atTop A
  have hγc : 0 < ENNReal.ofReal (γ * c₁) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [hQlen, (ENNReal.tendsto_nhds_zero.1 (hatom _ he)) _ hγc, hr.eventually_gt_atTop 0] with n h1 h2 hr0
  have hVn : IsCGauss P fun ω => dil (r n) (V ω) := ⟨(measurable_dil _).comp hV.gauss.measurable, hV.gauss.gaussian.comp_right fun x => r n • x, fun x => hV.gauss.centered _⟩
  refine (measure_mono fun ω hω => ?_).trans ((H P (fun ω => dil (r n) (V ω)) hVn (fun x => hV.var _) (A / r n) γ γ hγ.le hγ.le (fun x y hxy => hdec _ _ fun hno => hxy fun j => ?_) (φ n + f i) (Q n) c₁ hc₁0 (hQ n).continuousOn h1 fun x => (le_iSup (fun z => wTime ψ (φ n + f i) (Q n) {t | Q n t ∈ cbox z (A / r n)}) x).trans h2).trans hγε)
  · by_contra hno
    refine hω ⟨a n, cle hsρ.le (ha n), b n, cle hsρ.le (hb n), (pathMet_le_lfppLen (hQ n)).trans_lt ?_⟩
    have h3 : lfppLen ψ (fun x => (φ n + f i) x + dil (r n) (V ω) x) (Q n) ≤ ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * c₁) := not_lt.1 hno
    refine lt_of_le_of_lt ((lfppLen_le_mul hψ (φ := fun x => (φ n + f i) x + dil (r n) (V ω) x) (η := 2 * η) fun t ht => ?_).trans (mul_le_mul' le_rfl h3)) ?_
    · have := (abs_le.1 (hi _ (cle (by linarith) (hQK n ht)))).1
      simp only [ContinuousMap.add_apply]
      linarith
    · have hE0 : 0 < ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) := ENNReal.ofReal_pos.2 (by positivity)
      refine lt_of_le_of_lt ?_ (ENNReal.mul_right_strictMono hE0.ne' ENNReal.ofReal_ne_top hc2)
      change _ ≤ ENNReal.ofReal _ * ENNReal.ofReal c'
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hηc.le (by positivity : (0 : ℝ) ≤ 2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2))
      calc _ = 2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * (Real.exp (ψ * (2 * η)) * c₁) := by ring
        _ ≤ _ := this
  · have := hno j
    change |r n * y j - r n * x j| ≤ A at this
    rw [← mul_sub, abs_mul, abs_of_pos hr0] at this
    rw [le_div_iff₀ hr0]; linarith

end AlmostSureLFPP.Upc
