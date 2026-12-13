import LocalMeasureNonexistence.Defs.Basic
import HigherDimLQGMetric.CM.Holder
import HigherDimLQGMetric.Field.Measurable
import HigherDimLQGMetric.LogEnergy.CM
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# ADM: admissibility of the reference field, Cameron–Martin for `hatHLaw`, law transfer (packet P-LM-ADM)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, Definition 1.1 (`.txt` l. 35–41: admissible random
distributions), l. 159–160 (the Cameron–Martin theorem), l. 521–526 (the countable cover of `U` and the transfer of
almost-sure properties of the assignment along absolute continuity). Plan `planning/PACKETS-LM.md`, card ADM; the three
headlines are copied byte-for-byte from the normative probe `planning/drafts/PLAN-LM/Probe.lean` (l. 218–220, 224–227,
231–234).

Graph nodes closed here (see the docstrings):
* `ext:cameron-martin` — `hatHLaw_map_addFun_ac` (headline; the library's `map_shiftNorm_ac` for the normalized LGF plus
  the independent constant) and `exists_cutoff_mul_isCMBounded` (`χ·f` is a Cameron–Martin shift for `f` smooth near a
  compact; library `exists_isCMBounded`).
* `LM:prop4.1#law-transfer` — `ae_mem_of_map_ac` (two probability spaces), `ae_assignment_mem_of_map_ac`,
  `pos_assignment_mem_of_map_ac` (the property of the assignment, both forms of the contract), and the headline
  `ae_of_map_ac`.
* `LM:thm1.2#cover` — `exists_ratBall_cover` (rational balls inside the admissibility neighbourhoods form a basis of `U`)
  and `exists_countable_ratBall_cover` (the countable cover); `isAdmissible_restrictOn` (restriction of an admissible field
  to a subdomain is admissible) and `map_restrictOn_ac_of_le` (admissibility neighbourhoods may be shrunk).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Adm

variable {d : ℕ}

/-! ### Law transfer along absolute continuity (`LM:prop4.1#law-transfer`) -/

/-- **Law transfer** (`LM:prop4.1#law-transfer`, LM l. 379–381, 523–525; general form with two probability spaces): if
`Law(f) ≪ Law(g)` and `g ∈ S` almost surely for a measurable `S`, then `f ∈ S` almost surely. -/
theorem ae_mem_of_map_ac {α α' β : Type*} [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure α'} {f : α → β} {g : α' → β} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hac : μ.map f ≪ ν.map g) {S : Set β} (hS : MeasurableSet S) (hp : ∀ᵐ x ∂ν, g x ∈ S) :
    ∀ᵐ x ∂μ, f x ∈ S := by
  have h1 : ν.map g Sᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hg hS.compl]
    exact ae_iff.1 hp
  have h2 : μ.map f Sᶜ = 0 := hac h1
  rw [Measure.map_apply_of_aemeasurable hf hS.compl] at h2
  exact ae_iff.2 h2

/-- ADM (B0.2): transfer of an almost-sure MEASURABLE event along `≪` of laws. (The first draft had an arbitrary
predicate `p`; that is false: trivial σ-algebra on `β`, `g ≡ y₀`, `f ≡ y₁`, `p = (· ≠ y₁)`.) -/
theorem ae_of_map_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure α}
    {f g : α → β} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hac : μ.map f ≪ ν.map g) {S : Set β}
    (hS : MeasurableSet S) (hp : ∀ᵐ x ∂ν, g x ∈ S) : ∀ᵐ x ∂μ, f x ∈ S := by
  exact ae_mem_of_map_ac hf hg hac hS hp

/-- **Law transfer of a property of the assignment** (`LM:prop4.1#law-transfer`, contract `lm.prop4.1#law-transfer`,
first form; LM l. 355–361, 379–386, 523–525): on a domain `W`, if `Law(h) ≪ Law(h′)` on `𝒟'(W)` and `m^W_{h′} ∈ S` almost
surely for a measurable set `S` of measures, then `m^W_h ∈ S` almost surely (`m^W` measurable, `LM:A-measurable`). -/
theorem ae_assignment_mem_of_map_ac (m : Assignment d) (W : Domain d) (hm : Measurable (m W)) {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {h : Ω → DistOn W.1}
    {h' : Ω' → DistOn W.1} (hh : AEMeasurable h P) (hh' : AEMeasurable h' P') (hac : P.map h ≪ P'.map h')
    {S : Set (Measure W.1)} (hS : MeasurableSet S) (hS' : ∀ᵐ ω ∂P', m W (h' ω) ∈ S) :
    ∀ᵐ ω ∂P, m W (h ω) ∈ S :=
  ae_mem_of_map_ac (S := m W ⁻¹' S) hh hh' hac (hm hS) hS'

/-- **Law transfer of a property of the assignment**, positive-probability form (`LM:prop4.1#law-transfer`, contract
`lm.prop4.1#law-transfer`, second form; LM l. 355–361): if `Law(h′) ≪ Law(h)` on `𝒟'(W)` and `P′[m^W_{h′} ∈ S] > 0`, then
`P[m^W_h ∈ S] > 0`. -/
theorem pos_assignment_mem_of_map_ac (m : Assignment d) (W : Domain d) (hm : Measurable (m W)) {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {h : Ω → DistOn W.1}
    {h' : Ω' → DistOn W.1} (hh : AEMeasurable h P) (hh' : AEMeasurable h' P') (hac : P'.map h' ≪ P.map h)
    {S : Set (Measure W.1)} (hS : MeasurableSet S) (hpos : 0 < P' {ω | m W (h' ω) ∈ S}) :
    0 < P {ω | m W (h ω) ∈ S} := by
  rw [pos_iff_ne_zero] at hpos ⊢
  intro h0
  have hc : ∀ᵐ ω ∂P, m W (h ω) ∈ Sᶜ := by
    rw [ae_iff]; simpa only [mem_compl_iff, not_not] using h0
  have hc' := ae_assignment_mem_of_map_ac m W hm hh' hh hac hS.compl hc
  rw [ae_iff] at hc'
  exact hpos (by simpa only [mem_compl_iff, not_not] using hc')

/-! ### Balls and shrinking of admissibility neighbourhoods -/

/-- A ball `B(x, ε)` with `B(x, 2ε) ⊆ O`: relatively compact in `O`. -/
private theorem ball_closure_props {O : Set (Rd d)} {x : Rd d} {ε : ℝ} (hε : 0 < ε) (hO : ball x ε ⊆ O) :
    IsCompact (closure (ball x (ε / 2))) ∧ closure (ball x (ε / 2)) ⊆ O ∧ ball x (ε / 2) ⊆ O := by
  have hcl : closure (ball x (ε / 2)) ⊆ closedBall x (ε / 2) := closure_ball_subset_closedBall
  have hcb : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
  exact ⟨(isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure hcl,
    hcl.trans (hcb.trans hO), (ball_subset_closedBall.trans hcb).trans hO⟩

/-- **Admissibility neighbourhoods may be shrunk** (part of `LM:thm1.2#cover`: "restricting `≪` to a smaller open set is
a pushforward"): if `Law(h|_V) ≪ Law(Ĥ|_V)` and `W ≤ V`, then `Law(h|_W) ≪ Law(Ĥ|_W)`. -/
theorem map_restrictOn_ac_of_le (hd : 2 ≤ d) {U V W : TopologicalSpace.Opens (Rd d)} (hVU : V ≤ U) (hWV : W ≤ V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistOn U} (hh : Measurable h)
    (hac : P.map (fun ω => restrictOn hVU (h ω)) ≪ (hatHLaw d hd).map (restrictTo V)) :
    P.map (fun ω => restrictOn (hWV.trans hVU) (h ω)) ≪ (hatHLaw d hd).map (restrictTo W) := by
  have h1 := hac.map (measurable_restrictOn hWV)
  rw [Measure.map_map (g := restrictOn hWV) (f := fun ω => restrictOn hVU (h ω)) (measurable_restrictOn hWV)
      ((measurable_restrictOn hVU).comp hh),
    Measure.map_map (measurable_restrictOn hWV) (measurable_restrictTo V)] at h1
  have e1 : (restrictOn hWV ∘ fun ω => restrictOn hVU (h ω)) = fun ω => restrictOn (hWV.trans hVU) (h ω) := by
    funext ω; exact restrictOn_restrictOn hVU hWV (h ω)
  have e2 : (restrictOn hWV ∘ restrictTo V) = restrictTo (d := d) W := by
    funext g; exact restrictOn_restrictTo hWV g
  rwa [e1, e2] at h1

/-- **Restriction of an admissible field to a subdomain is admissible** (node theorem of ADM, used for
`LM:thm1.2#cover` and by ZERO/INFU/CENTRE): `h` admissible on `U` and `V ≤ U` give `h|_V` admissible on `V`. -/
theorem isAdmissible_restrictOn (hd : 2 ≤ d) {U V : TopologicalSpace.Opens (Rd d)} (hVU : V ≤ U) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistOn U} (hadm : IsAdmissible hd U P h) :
    IsAdmissible hd V P (fun ω => restrictOn hVU (h ω)) := by
  refine ⟨(measurable_restrictOn hVU).comp hadm.1, fun x hxV => ?_⟩
  obtain ⟨W, hWU, hxW, -, -, hac⟩ := hadm.2 x (hVU hxV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (W.isOpen.inter V.isOpen) x ⟨hxW, hxV⟩
  obtain ⟨hc, hcl, hsub⟩ := ball_closure_props hε (hball.trans inter_subset_right)
  let B : TopologicalSpace.Opens (Rd d) := ⟨ball x (ε / 2), isOpen_ball⟩
  have hBV : B ≤ V := hsub
  have hBW : B ≤ W := fun y hy =>
    (hball (ball_subset_ball (by linarith : ε / 2 ≤ ε) hy)).1
  refine ⟨B, hBV, mem_ball_self (by linarith), hc, hcl, ?_⟩
  have key := map_restrictOn_ac_of_le hd hWU hBW hadm.1 hac
  have e : (fun ω => restrictOn hBV (restrictOn hVU (h ω))) = fun ω => restrictOn (hBW.trans hWU) (h ω) := by
    funext ω; rw [restrictOn_restrictOn]
  rw [e]; exact key

/-! ### The reference field is admissible -/

/-- `ĥ = h̄ + C` is a measurable random distribution on `hatP`. -/
theorem measurable_hatField : Measurable (hatField (d := d)) := measurable_addConst

/-- `Law(ĥ|_V) = hatHLaw|_V` on `hatP` (by definition of `hatHLaw`). -/
theorem map_restrictTo_hatField (hd : 2 ≤ d) (V : TopologicalSpace.Opens (Rd d)) :
    (hatP d).map (fun p => restrictTo V (hatField p)) = (hatHLaw d hd).map (restrictTo V) := by
  rw [show (hatHLaw d hd) = (hatP d).map hatField from rfl,
    Measure.map_map (measurable_restrictTo V) measurable_hatField]
  rfl

/-- `ĥ` is admissible on every open set `U` (the neighbourhoods are small balls; the laws are equal). -/
theorem isAdmissible_hat_opens (hd : 2 ≤ d) (U : TopologicalSpace.Opens (Rd d)) :
    IsAdmissible hd U (hatP d) (fun p => restrictTo U (hatField p)) := by
  refine ⟨(measurable_restrictTo U).comp measurable_hatField, fun x hx => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  obtain ⟨hc, hcl, hsub⟩ := ball_closure_props hε hball
  let B : TopologicalSpace.Opens (Rd d) := ⟨ball x (ε / 2), isOpen_ball⟩
  have hBU : B ≤ U := hsub
  refine ⟨B, hBU, mem_ball_self (by linarith), hc, hcl, ?_⟩
  have e : (fun p => restrictOn hBU (restrictTo U (hatField p))) = fun p => restrictTo B (hatField (d := d) p) := by
    funext p; exact restrictOn_restrictTo hBU _
  rw [e, map_restrictTo_hatField hd B]

/-- ADM: `ĥ` is admissible on every domain (law `hatHLaw` by definition). -/
theorem isAdmissible_hat (hd : 2 ≤ d) (U : Domain d) :
    IsAdmissible hd U.1 (hatP d) (fun p => restrictTo U.1 (hatField p)) := by
  exact isAdmissible_hat_opens hd U.1

/-! ### Cameron–Martin for `hatHLaw` (`ext:cameron-martin`) -/

/-- `(h + c) + F = shiftNorm h F + (c + ⨍_{S¹} F)`. -/
private theorem addFun_addConst_eq_shiftNorm (g : DistRd d) (c : ℝ) (F : C(Rd d, ℝ)) :
    addFun (addConst g c) F = addConst (shiftNorm g F) (c + ∫ u, F u ∂(unitSphereProb d)) := by
  rw [shiftNorm, addConst_addConst, addFun_addConst]
  congr 1; ring

/-- ADM (Lemma 2.1(ii) for the reference field): Cameron–Martin shifts preserve `hatHLaw` up to equivalence
(`map_shiftNorm_ac` + an independent constant; every `C_c^∞` function is `IsCMBounded`, `exists_isCMBounded`).
Closes `ext:cameron-martin` (contract `lm.ext:cameron-martin`, bound by route GCR B1 to `map_shiftNorm_ac` /
`exists_isCMBounded`; LM l. 159–160). -/
theorem hatHLaw_map_addFun_ac (hd : 2 ≤ d) (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C) :
    (hatHLaw d hd).map (fun g => addFun g F) ≪ hatHLaw d hd ∧
      hatHLaw d hd ≪ (hatHLaw d hd).map (fun g => addFun g F) := by
  obtain ⟨hprob, hnorm, -⟩ := normLGFLaw_spec d hd
  set a : ℝ := ∫ u, F u ∂(unitSphereProb d) with ha
  set μ : Measure (DistRd d) := normLGFLaw d with hμ
  set N : Measure ℝ := gaussianReal 0 1 with hN
  have : IsProbabilityMeasure μ := hprob
  have hA : Measurable fun p : DistRd d × ℝ => addConst p.1 p.2 := measurable_addConst
  have hS : Measurable fun g : DistRd d => shiftNorm g F :=
    (measurable_addConst_left _).comp (measurable_addFun_left F)
  have hT : Measurable fun c : ℝ => c + a := measurable_add_const a
  -- the shifted law as the image of a product law
  have hshift : (hatHLaw d hd).map (fun g => addFun g F) =
      ((μ.map fun g => shiftNorm g F).prod (N.map fun c => c + a)).map fun p => addConst p.1 p.2 := by
    rw [Measure.map_prod_map μ N hS hT, Measure.map_map hA (hS.prodMap hT), hatHLaw,
      Measure.map_map (measurable_addFun_left F) hA]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    exact addFun_addConst_eq_shiftNorm p.1 p.2 F
  have hcm := map_shiftNorm_ac (P := μ) hd hnorm F hF
  simp only [id_eq, Measure.map_id] at hcm
  have hgauss : N.map (fun c => c + a) = gaussianReal (0 + a) 1 := gaussianReal_map_add_const a
  have hN1 : N.map (fun c => c + a) ≪ N := by
    rw [hgauss]
    exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  have hN2 : N ≪ N.map (fun c => c + a) := by
    rw [hgauss]
    exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  have hhat : hatHLaw d hd = (μ.prod N).map fun p => addConst p.1 p.2 := rfl
  rw [hshift, hhat]
  exact ⟨(hcm.1.prod hN1).map hA, (hcm.2.prod hN2).map hA⟩

/-- **`χ·f` is a Cameron–Martin shift for `f` smooth near a compact** (node theorem of ADM for `ext:cameron-martin`):
for `K` compact inside an open `O` and `f` smooth on `O`, there is a smooth cutoff `χ` (values in `[0,1]`, compact support
inside `O`, `χ = 1` on an open neighbourhood `V` of `K`) such that `χ·f` is smooth, compactly supported and
`IsCMBounded` (library `exists_isCMBounded`). -/
theorem exists_cutoff_mul_isCMBounded (hd : 1 ≤ d) {K O : Set (Rd d)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) {f : Rd d → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f O) :
    ∃ χ : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∃ V : Set (Rd d), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => χ x * f x) ∧ HasCompactSupport (fun x => χ x * f x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ IsCMBounded (fun x => χ x * f x) C := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  have hdisj : Disjoint (thickening δ K)ᶜ (cthickening (δ / 2) K) := by
    rw [disjoint_compl_left_iff_subset]
    exact cthickening_subset_thickening' hδ (by linarith) K
  obtain ⟨χ, hχs, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) isOpen_thickening.isClosed_compl isClosed_cthickening hdisj
  have hsupp : Function.support χ ⊆ thickening δ K := by
    intro x hx
    by_contra hxn
    exact hx ((hχ0 x).1 hxn)
  have htsupp : tsupport χ ⊆ cthickening δ K :=
    (closure_mono hsupp).trans (closure_thickening_subset_cthickening δ K)
  have hcpt : HasCompactSupport χ :=
    HasCompactSupport.intro' (hK.cthickening (r := δ)) isClosed_cthickening
      (fun x hx => by
        by_contra h
        exact hx ((hsupp.trans (thickening_subset_cthickening δ K)) (by simpa using h)))
  have htO : tsupport χ ⊆ O := htsupp.trans hδO
  have hprod : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => χ x * f x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact (hχs.contDiffAt).mul (hf.contDiffAt (hO.mem_nhds hx))
    · have hxt : x ∉ tsupport χ := fun h => hx (htO h)
      have hev : (fun y => χ y * f y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxt] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hprodc : HasCompactSupport (fun x => χ x * f x) := hcpt.mul_right
  obtain ⟨C, hC, hCM⟩ := exists_isCMBounded hd hprod hprodc
  refine ⟨χ, hχs, hcpt, htO, fun x => hχr (mem_range_self x), ⟨thickening (δ / 2) K, isOpen_thickening,
    self_subset_thickening hδ2 K, fun x hx => (hχ1 x).1 (thickening_subset_cthickening _ _ hx)⟩, hprod, hprodc,
    C, hC, hCM⟩

/-! ### The countable cover by rational balls (`LM:thm1.2#cover`) -/

/-- **Rational balls inside admissibility neighbourhoods form a basis of `U`** (`LM:thm1.2#cover`, contract
`lm.thm1.2#cover`; LM l. 521–526): for `h` admissible on `U`, every `x ∈ U` and every open `O ∋ x`, some rational ball
`B = B(q_i, 1/(j+1))` (a domain, `ratBallD`) satisfies `x ∈ B ⊆ O`, `closure B` compact and `⊆ U`, and
`Law(h|_B) ≪ Law(Ĥ|_B)`. The family depends only on the law of `h` (the deterministic neighbourhoods of Definition 1.1). -/
theorem exists_ratBall_cover (hd : 2 ≤ d) {U : TopologicalSpace.Opens (Rd d)} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistOn U} (hadm : IsAdmissible hd U P h) {x : Rd d} (hx : x ∈ U)
    {O : Set (Rd d)} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (i j : ℕ) (hle : (ratBallD d i j).1 ≤ U), x ∈ (ratBallD d i j).1 ∧
      ((ratBallD d i j).1 : Set (Rd d)) ⊆ O ∧ IsCompact (closure ((ratBallD d i j).1 : Set (Rd d))) ∧
      closure ((ratBallD d i j).1 : Set (Rd d)) ⊆ U ∧
      P.map (fun ω => restrictOn hle (h ω)) ≪ (hatHLaw d hd).map (restrictTo (ratBallD d i j).1) := by
  obtain ⟨W, hWU, hxW, -, -, hac⟩ := hadm.2 x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((W.isOpen.inter hO).inter U.isOpen) x ⟨⟨hxW, hxO⟩, hx⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 4)
  set r : ℝ := 1 / ((j : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x hr0
  set q := TopologicalSpace.denseSeq (Rd d) i with hq
  have hB : ((ratBallD d i j).1 : Set (Rd d)) = ball q r := rfl
  have hcb : closedBall q r ⊆ ball x ε := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    calc dist y x ≤ dist y q + dist q x := dist_triangle _ _ _
      _ < r + r := by
          have : dist q x < r := by rw [dist_comm]; exact hi
          linarith
      _ < ε := by linarith
  have hBsub : ((ratBallD d i j).1 : Set (Rd d)) ⊆ ball x ε := by
    rw [hB]; exact ball_subset_closedBall.trans hcb
  have hcl : closure ((ratBallD d i j).1 : Set (Rd d)) ⊆ closedBall q r := by
    rw [hB]; exact closure_ball_subset_closedBall
  have hBW : (ratBallD d i j).1 ≤ W := fun y hy => (hball (hBsub hy)).1.1
  refine ⟨i, j, hBW.trans hWU, ?_, fun y hy => (hball (hBsub hy)).1.2,
    (isCompact_closedBall q r).of_isClosed_subset isClosed_closure hcl,
    fun y hy => (hball (hcb (hcl hy))).2, map_restrictOn_ac_of_le hd hWU hBW hadm.1 hac⟩
  show x ∈ ball q r
  rw [mem_ball]; exact hi

/-- **The countable cover** (`LM:thm1.2#cover`, LM l. 521–523): for `h` admissible on `U`, the set `s` of indices of
rational balls `B ≤ U` with `Law(h|_B) ≪ Law(Ĥ|_B)` is countable and these balls cover `U`. -/
theorem exists_countable_ratBall_cover (hd : 2 ≤ d) {U : TopologicalSpace.Opens (Rd d)} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistOn U} (hadm : IsAdmissible hd U P h) :
    ∃ s : Set (ℕ × ℕ), s.Countable ∧
      (∀ k ∈ s, ∃ hle : (ratBallD d k.1 k.2).1 ≤ U,
        P.map (fun ω => restrictOn hle (h ω)) ≪ (hatHLaw d hd).map (restrictTo (ratBallD d k.1 k.2).1)) ∧
      (⋃ k ∈ s, ((ratBallD d k.1 k.2).1 : Set (Rd d))) = U := by
  refine ⟨{k | ∃ hle : (ratBallD d k.1 k.2).1 ≤ U,
    P.map (fun ω => restrictOn hle (h ω)) ≪ (hatHLaw d hd).map (restrictTo (ratBallD d k.1 k.2).1)},
    Set.to_countable _, fun k hk => hk, ?_⟩
  apply Subset.antisymm
  · exact iUnion₂_subset fun k hk => hk.1
  · intro x hx
    obtain ⟨i, j, hle, hxB, -, -, -, hac⟩ := exists_ratBall_cover hd hadm hx isOpen_univ (mem_univ x)
    exact mem_iUnion₂.2 ⟨(i, j), ⟨hle, hac⟩, hxB⟩

end LocalMeasureNonexistence.Adm
