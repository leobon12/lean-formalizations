import LocalMeasureNonexistence.Adm.Phi
import LocalMeasureNonexistence.Infra.Affine

/-!
# POS: the cone mass is positive with positive `ν`-measure (packet P-LM-POS)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, proof of Proposition 4.1 (`.txt` l. 353–366): "Fix an
open ball `V` whose closure is contained in `A`. Its countably many rational translates cover `ℝ^d`. Since the global
measure is nonzero with positive probability, some such translate has positive mass with positive probability.
Stationarity of `X` and translation covariance imply `P[m^{ℝ^d}_X(V) > 0] > 0`. By locality, this is the same event for
the assignment on `V`. On `V`, the laws of `Φ_{ω,C}` and `X` are equivalent by Lemma 2.1, where `C` is an independent
standard normal. Applying locality on `D*` gives `(P ⊗ Law(C))[M > 0] > 0`. Since `Law(C)` has a positive Lebesgue
density, there exist `a > 0` and `L < ∞` such that `0 < ν{M > a, |c| ≤ L} < ∞`." Plan `planning/PACKETS-LM.md`, card POS;
the headline `exists_pos_coneMass` is copied byte-for-byte from the normative probe `planning/drafts/PLAN-LM/Probe.lean`
(l. 357–362).

Route GCR B1 / contract GCR C8: the reference field is `ĥ = h̄ + C` on `hatP d` (law `hatHLaw`), not `X`; the premise of
Proposition 4.1 is the split on `ĥ` (`hpos`).
* "Stationarity of `X`" is replaced by representative independence: for `a ∈ ℝ^d`, `ĥ(· + a) = h̄(· + a) + C` with
  `h̄(· + a)` a whole-space LGF (HDLM `IsWholeSpaceLGF.affineComp`) and `C ∼ N(0,1)` independent, so
  `Law(ĥ(· + a)) ∼ hatHLaw` (ADM-PHI `map_addConst_prod_ac`, i.e. RI `repIndep_main`): `map_affineComp_hatField_ac`.
* Translation covariance (3) on `U = Ũ = ℝ^d`, `f(x) = x + a`, `r = 1` (DIST `restrictOn_distAffine_restrictTo`).
* `Law(Φ_{·,C}|_V) ∼ hatHLaw|_V` is ADM-PHI `map_restrict_Phi_ac`; `Φ_{·,C}` is admissible on `D*` (ADM-PHI
  `isAdmissible_Phi`); law transfer of `{m^V(V) > 0}` is ADM `pos_assignment_mem_of_map_ac`.

Graph nodes closed here (see the docstrings):
* `LM:prop4.1#translate` — `pos_hat_ball` (every ball, not only balls with closure in `A`).
* `LM:prop4.1#M-positive` — `pos_coneMass_prod` (every probability space carrying a whole-space LGF).
* `LM:prop4.1#witness-aL` — `exists_witness_aL` (source form `0 < ν{M > a, |c| ≤ L} < ∞`); the headline
  `exists_pos_coneMass` drops `|c| ≤ L` and the finiteness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Cone

variable {d : ℕ}

/-- `hatP d` is a probability measure (`normLGFLaw_spec` and `gaussianReal`). -/
private theorem isProbabilityMeasure_hatP_pos (hd : 2 ≤ d) : IsProbabilityMeasure (hatP d) := by
  have := (normLGFLaw_spec d hd).1
  rw [hatP]
  infer_instance

/-- **Affine images of the reference field have law equivalent to `hatHLaw`** (replaces "stationarity of `X`", LM
l. 355–356, route GCR B1): `ĥ(r · + a) = h̄(r · + a) + C`, where `h̄(r · + a)` is a whole-space LGF (HDLM
`IsWholeSpaceLGF.affineComp`) and `C ∼ N(0,1)` is independent of it, so RI `repIndep_main` (through ADM-PHI
`map_addConst_prod_ac`) applies. -/
theorem map_affineComp_hatField_ac (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (a : Rd d) :
    (hatP d).map (fun p => affineComp r a (hatField p)) ≪ hatHLaw d hd ∧
      hatHLaw d hd ≪ (hatP d).map (fun p => affineComp r a (hatField p)) := by
  obtain ⟨hprob, hnorm, -⟩ := normLGFLaw_spec d hd
  have := hprob
  have hlgf : IsWholeSpaceLGF (fun g : DistRd d => affineComp r a g) (normLGFLaw d) :=
    hnorm.1.affineComp hr a
  have e : (fun p : DistRd d × ℝ => affineComp r a (hatField p)) =
      fun p => addConst (affineComp r a p.1) p.2 := by
    funext p
    exact affineComp_addConst hr a p.1 p.2
  rw [e]
  exact Adm.map_addConst_prod_ac hd (normLGFLaw d) (fun g => affineComp r a g) hlgf

/-- **Some fixed ball is charged with positive probability** (`LM:prop4.1#translate`, contract `lm.prop4.1#translate`;
LM l. 353–358; route GCR B1 / contract GCR C8: `ĥ` on `hatP` in place of `X`): if `m^{ℝ^d}_{ĥ}` is not almost surely zero,
then for EVERY ball `V = B(x₀, ρ)` (the source needs only balls with closure in `A`),
`hatP[m^{ℝ^d}_{ĥ}(V) > 0] > 0`. The balls `B(q_i, ρ)` (`q_i` dense) cover `ℝ^d`, so one of them is charged with positive
probability; translation covariance (3) on `ℝ^d` with `f(x) = x + (q_i − x₀)`, `r = 1` turns it into the charge of `V` by
`ĥ(· + q_i − x₀)`, whose law is `≪ Law(ĥ)` (`map_affineComp_hatField_ac`); law transfer (ADM). -/
theorem pos_hat_ball (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hcov : IsCovariant hd Q m)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0)
    (x0 : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < hatP d {p | 0 < m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' ball x0 ρ)} := by
  have := isProbabilityMeasure_hatP_pos hd
  -- some ball `B(q_i, ρ)` is charged with positive probability
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 0 < hatP d {p | 0 < m (univD d) (restrictTo (univD d).1 (hatField p))
      (Subtype.val ⁻¹' ball (TopologicalSpace.denseSeq (Rd d) i) ρ)} := by
    by_contra hcon
    push Not at hcon
    apply hpos
    have hall : ∀ᵐ p ∂(hatP d), ∀ i : ℕ, m (univD d) (restrictTo (univD d).1 (hatField p))
        (Subtype.val ⁻¹' ball (TopologicalSpace.denseSeq (Rd d) i) ρ) = 0 := by
      rw [ae_all_iff]
      intro i
      have h0 := nonpos_iff_eq_zero.1 (hcon i)
      rw [ae_iff]
      simpa only [pos_iff_ne_zero] using h0
    filter_upwards [hall] with p hp
    refine Measure.measure_univ_eq_zero.1 (measure_mono_null (fun y _ => ?_) (measure_iUnion_null hp))
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt (y : Rd d) hρ
    exact mem_iUnion.2 ⟨j, Set.mem_preimage.2 (mem_ball.2 hj)⟩
  set q : Rd d := TopologicalSpace.denseSeq (Rd d) i with hq
  set a : Rd d := q - x0 with ha
  have hf : ∀ x ∈ (univD d).1, (1 : ℝ) • x + a ∈ (univD d).1 := fun _ _ => trivial
  have hcv := hcov (univD d) (hatP d) (fun p => restrictTo (univD d).1 (hatField p))
    (Adm.isAdmissible_hat hd (univD d)) (univD d) a 1 one_pos hf
  have hA : MeasurableSet (Subtype.val ⁻¹' ball x0 ρ : Set (univD d).1) :=
    measurable_subtype_coe measurableSet_ball
  have hdist : ∀ x : Rd d, dist (x + a) q = dist x x0 := by
    intro x
    rw [dist_eq_norm, dist_eq_norm, ha]
    congr 1
    abel
  have himg : (fun x : (univD d).1 => (⟨(1 : ℝ) • x.1 + a, hf x.1 x.2⟩ : (univD d).1)) ''
      (Subtype.val ⁻¹' ball x0 ρ) = Subtype.val ⁻¹' ball q ρ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine Set.mem_preimage.2 (mem_ball.2 ?_)
      show dist ((1 : ℝ) • x.1 + a) q < ρ
      rw [one_smul, hdist]
      exact mem_ball.1 (Set.mem_preimage.1 hx)
    · intro hy
      refine ⟨⟨y.1 - a, trivial⟩, ?_, ?_⟩
      · refine Set.mem_preimage.2 (mem_ball.2 ?_)
        show dist (y.1 - a) x0 < ρ
        rw [← hdist, sub_add_cancel]
        exact mem_ball.1 (Set.mem_preimage.1 hy)
      · apply Subtype.ext
        show (1 : ℝ) • (y.1 - a) + a = y.1
        rw [one_smul, sub_add_cancel]
  -- covariance: `m^{ℝ^d}_{ĥ(· + a)}(V) = m^{ℝ^d}_{ĥ}(B(q, ρ))` almost surely
  have hev : ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (affineComp 1 a (hatField p)))
      (Subtype.val ⁻¹' ball x0 ρ) = m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' ball q ρ) := by
    filter_upwards [hcv] with p hp
    have h1 := hp _ hA
    rw [himg, Infra.restrictOn_distAffine_restrictTo one_pos a hf (hatField p) (Q * Real.log 1),
      Real.log_one, mul_zero, addConst_zero] at h1
    exact h1
  have hpos' : 0 < hatP d {p | m (univD d) (restrictTo (univD d).1 (affineComp 1 a (hatField p))) ∈
      {μ : Measure (univD d).1 | 0 < μ (Subtype.val ⁻¹' ball x0 ρ)}} := by
    refine lt_of_lt_of_le hi (measure_mono_ae ?_)
    filter_upwards [hev] with p hp hmem
    show 0 < m (univD d) (restrictTo (univD d).1 (affineComp 1 a (hatField p))) (Subtype.val ⁻¹' ball x0 ρ)
    rw [hp]
    exact hmem
  have hac : (hatP d).map (fun p => restrictTo (univD d).1 (affineComp 1 a (hatField p))) ≪
      (hatP d).map (fun p => restrictTo (univD d).1 (hatField p)) := by
    rw [Adm.map_restrictTo_hatField hd (univD d).1]
    have h1 := ((map_affineComp_hatField_ac hd one_pos a).1).map (measurable_restrictTo (univD d).1)
    have hmf : Measurable fun p : DistRd d × ℝ => affineComp 1 a (hatField p) :=
      (measurable_affineComp 1 a).comp Adm.measurable_hatField
    rwa [Measure.map_map (measurable_restrictTo (univD d).1) hmf] at h1
  have hS : MeasurableSet {μ : Measure (univD d).1 | 0 < μ (Subtype.val ⁻¹' ball x0 ρ)} :=
    measurableSet_lt measurable_const (Measure.measurable_coe hA)
  exact Adm.pos_assignment_mem_of_map_ac m (univD d) (hm (univD d))
    ((measurable_restrictTo (univD d).1).comp Adm.measurable_hatField).aemeasurable
    (((measurable_restrictTo (univD d).1).comp (measurable_affineComp 1 a)).comp
      Adm.measurable_hatField).aemeasurable hac hS hpos'

/-- **`M > 0` with positive probability for `c = C ∼ N(0,1)`** (`LM:prop4.1#M-positive`, contract
`lm.prop4.1#M-positive`; LM l. 360–363; route GCR B1 / contract GCR C8): for every whole-space LGF `H` on a probability
space `(Ω, P)`, `(P ⊗ N(0,1))[M > 0] > 0`. The ball `V = B(x₀, (1 − e^{-1})/4)`, `|x₀| = (1 + e^{-1})/2`, has closure in
`A`; `hatP[m^{ℝ^d}_{ĥ}(V) > 0] > 0` (`pos_hat_ball`); locality (2) for `ĥ` on `ℝ^d → V`; the law transfer along
`hatHLaw|_V ≪ Law(Φ_{·,C}|_V)` (ADM-PHI `map_restrict_Phi_ac`, ADM `pos_assignment_mem_of_map_ac`); locality (2) for the
admissible `Φ_{·,C}` (ADM-PHI `isAdmissible_Phi`) on `D* → V`; `V ⊆ A`. -/
theorem pos_coneMass_prod (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P)
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) :
    0 < (P.prod (gaussianReal 0 1)) {p | 0 < coneMass hd m Q H p} := by
  have := isProbabilityMeasure_hatP_pos hd
  -- the ball `V = B(x₀, ρ)` with closure inside `A`
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  set s : ℝ := (1 + Real.exp (-1)) / 2 with hs
  set ρ : ℝ := (1 - Real.exp (-1)) / 4 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  obtain ⟨x0, hx0⟩ : ∃ x0 : Rd d, ‖x0‖ = s :=
    ⟨PiLp.single 2 (⟨0, by omega⟩ : Fin d) s, by
      rw [PiLp.norm_single, Real.norm_of_nonneg hs0]⟩
  have hcb : ∀ y ∈ closedBall x0 ρ, Real.exp (-1) < ‖y‖ ∧ ‖y‖ < 1 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le y x0
    have h2 := norm_sub_norm_le x0 y
    rw [norm_sub_rev x0 y] at h2
    constructor <;> linarith
  have hne : ∀ y ∈ closedBall x0 ρ, y ≠ 0 := fun y hy h0 => by
    have := (hcb y hy).1
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨V, hV⟩ : ∃ V : Domain d, (V.1 : Set (Rd d)) = ball x0 ρ :=
    ⟨⟨⟨ball x0 ρ, isOpen_ball⟩, (convex_ball x0 ρ).isConnected (nonempty_ball.2 hρ)⟩, rfl⟩
  have hVball : ∀ x : V.1, (x : Rd d) ∈ closedBall x0 ρ := fun x =>
    ball_subset_closedBall (by rw [← hV]; exact x.2)
  have hVU : V.1 ≤ (univD d).1 := fun _ _ => trivial
  have hcl : closure (V.1 : Set (Rd d)) ⊆ closedBall x0 ρ := by
    rw [hV]; exact closure_ball_subset_closedBall
  have hVD : V.1 ≤ (dstar hd).1 := fun y hy => hne y (ball_subset_closedBall (by rw [← hV]; exact hy))
  have hVc : IsCompact (closure (V.1 : Set (Rd d))) :=
    (isCompact_closedBall x0 ρ).of_isClosed_subset isClosed_closure hcl
  have hV0 : (0 : Rd d) ∉ closure (V.1 : Set (Rd d)) := fun h => hne 0 (hcl h) rfl
  -- `hatP[m^{ℝ^d}_{ĥ}(V) > 0] > 0`
  have hball := pos_hat_ball hd Q m hm hcov hpos x0 hρ
  -- locality for `ĥ` on `ℝ^d → V`
  have hl1 := hloc (univD d) (hatP d) (fun p => restrictTo (univD d).1 (hatField p))
    (Adm.isAdmissible_hat hd (univD d)) V hVU
  have himg1 : (fun x : V.1 => (⟨x.1, hVU x.2⟩ : (univD d).1)) '' univ = Subtype.val ⁻¹' ball x0 ρ := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      show x.1 ∈ ball x0 ρ
      rw [← hV]
      exact x.2
    · intro hy
      exact ⟨⟨y.1, show y.1 ∈ (V.1 : Set (Rd d)) by rw [hV]; exact hy⟩, mem_univ _, rfl⟩
  have hV1 : 0 < hatP d {p | m V (restrictTo V.1 (hatField p)) ∈ {μ : Measure V.1 | 0 < μ univ}} := by
    refine lt_of_lt_of_le hball (measure_mono_ae ?_)
    filter_upwards [hl1] with p hp hmem
    have h1 := hp univ MeasurableSet.univ
    rw [himg1, restrictOn_restrictTo hVU] at h1
    show 0 < m V (restrictTo V.1 (hatField p)) univ
    rw [← h1]
    exact hmem
  -- law transfer to `Φ_{·,C}|_V`
  have hS : MeasurableSet {μ : Measure V.1 | 0 < μ univ} :=
    measurableSet_lt measurable_const (Measure.measurable_coe MeasurableSet.univ)
  have hac : (hatP d).map (fun p => restrictTo V.1 (hatField p)) ≪
      (P.prod (gaussianReal 0 1)).map (fun p => restrictOn hVD (Phi hd Q H p)) := by
    rw [Adm.map_restrictTo_hatField hd V.1]
    exact (Adm.map_restrict_Phi_ac hd Q P H hH V.1 hVD hVc hV0).2
  have hV2 := Adm.pos_assignment_mem_of_map_ac m V (hm V)
    ((measurable_restrictOn hVD).comp (Adm.measurable_Phi hd Q hH.measurable)).aemeasurable
    ((measurable_restrictTo V.1).comp Adm.measurable_hatField).aemeasurable hac hS hV1
  -- locality for `Φ_{·,C}` on `D* → V`, and `V ⊆ A`
  have hl2 := hloc (dstar hd) (P.prod (gaussianReal 0 1)) (Phi hd Q H) (Adm.isAdmissible_Phi hd Q P H hH) V hVD
  have hsub : (fun x : V.1 => (⟨x.1, hVD x.2⟩ : (dstar hd).1)) '' univ ⊆ annulusSet hd 0 := by
    rintro _ ⟨x, -, rfl⟩
    have h1 := hcb x.1 (hVball x)
    show Real.exp (-((0 : ℕ) : ℝ) - 1) < ‖(x : Rd d)‖ ∧ ‖(x : Rd d)‖ < Real.exp (-((0 : ℕ) : ℝ))
    rw [Nat.cast_zero, neg_zero, zero_sub, Real.exp_zero]
    exact h1
  refine lt_of_lt_of_le hV2 (measure_mono_ae ?_)
  filter_upwards [hl2] with p hp hmem
  have h1 := hp univ MeasurableSet.univ
  show 0 < m (dstar hd) (Phi hd Q H p) (annulusSet hd 0)
  calc (0 : ℝ≥0∞) < m V (restrictOn hVD (Phi hd Q H p)) univ := hmem
    _ = m (dstar hd) (Phi hd Q H p) ((fun x : V.1 => (⟨x.1, hVD x.2⟩ : (dstar hd).1)) '' univ) := h1.symm
    _ ≤ m (dstar hd) (Phi hd Q H p) (annulusSet hd 0) := measure_mono hsub

/-- **Witnesses `a > 0`, `L < ∞`** (`LM:prop4.1#witness-aL`, contract `lm.prop4.1#witness-aL`, source form; LM
l. 364–366; route GCR B1 / contract GCR C8): `0 < ν{M > a, |c| ≤ L} < ∞` with `ν = P ⊗ dc` (`scaleNu`). From
`(P ⊗ N(0,1))[M > 0] > 0` (`pos_coneMass_prod`) and `N(0,1) ≪ Leb` (Mathlib `gaussianReal_absolutelyContinuous`),
`ν{M > 0} > 0`; the sets `{M > (n+1)⁻¹, |c| ≤ n}` exhaust `{M > 0}`; `ν{|c| ≤ L} = 2L`. -/
theorem exists_witness_aL (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (H : (ℤ → E) → DistRd d) (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) :
    ∃ a : ℝ≥0∞, 0 < a ∧ a ≠ ∞ ∧ ∃ L : ℝ, 0 < scaleNu μ {p | a < coneMass hd m Q H p ∧ |p.2| ≤ L} ∧
      scaleNu μ {p | a < coneMass hd m Q H p ∧ |p.2| ≤ L} < ∞ := by
  have h1 := pos_coneMass_prod hd Q m hm hloc hcov (Measure.infinitePi fun _ : ℤ => μ) H hH hpos
  -- `N(0,1) ≪ Leb`
  have hac : (Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1) ≪ scaleNu μ :=
    (Measure.AbsolutelyContinuous.refl _).prod (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have h2 : scaleNu μ {p | 0 < coneMass hd m Q H p} ≠ 0 := fun h0 => h1.ne' (hac h0)
  -- exhaustion of `{M > 0}`
  have hcover : {p | 0 < coneMass hd m Q H p} ⊆
      ⋃ n : ℕ, {p | ((n : ℝ≥0∞) + 1)⁻¹ < coneMass hd m Q H p ∧ |p.2| ≤ (n : ℝ)} := by
    intro p hp
    obtain ⟨n1, hn1⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hp)
    obtain ⟨n2, hn2⟩ := exists_nat_ge |p.2|
    refine mem_iUnion.2 ⟨n1 + n2, ?_, ?_⟩
    · calc (((n1 + n2 : ℕ) : ℝ≥0∞) + 1)⁻¹ ≤ (n1 : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.2 (by exact_mod_cast (by omega : n1 ≤ n1 + n2 + 1))
        _ < coneMass hd m Q H p := hn1
    · calc |p.2| ≤ (n2 : ℝ) := hn2
        _ ≤ ((n1 + n2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n2 ≤ n1 + n2)
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      scaleNu μ {p | ((n : ℝ≥0∞) + 1)⁻¹ < coneMass hd m Q H p ∧ |p.2| ≤ (n : ℝ)} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h2 (measure_mono_null hcover (measure_iUnion_null hcon))
  refine ⟨((n : ℝ≥0∞) + 1)⁻¹, ENNReal.inv_pos.2 (by simp), by simp, n, pos_iff_ne_zero.2 hn, ?_⟩
  calc scaleNu μ {p | ((n : ℝ≥0∞) + 1)⁻¹ < coneMass hd m Q H p ∧ |p.2| ≤ (n : ℝ)}
      ≤ scaleNu μ (univ ×ˢ Icc (-(n : ℝ)) n) := measure_mono fun p hp => ⟨mem_univ _, abs_le.1 hp.2⟩
    _ = (Measure.infinitePi fun _ : ℤ => μ) univ * volume (Icc (-(n : ℝ)) n) := by
        rw [scaleNu, Measure.prod_prod]
    _ < ∞ := by
        rw [measure_univ, one_mul, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top

/-- POS (`LM:prop4.1#translate`, `#M-positive`, `#witness-aL`, `LM:prop4.1#law-transfer`): if `m^{ℝ^d}_ĥ` is not
a.s. zero then `ν{M > a} > 0` for some `a > 0`.

Headline of packet POS (probe l. 357–362; LM l. 353–366): the source witness `0 < ν{M > a, |c| ≤ L}`
(`exists_witness_aL`) without the bound on `c` and the finiteness (unused by Lemma 3.1, SIMPLER note of the graph). -/
theorem exists_pos_coneMass (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (H : (ℤ → E) → DistRd d) (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) :
    ∃ a : ℝ≥0∞, 0 < a ∧ 0 < scaleNu μ {p | a < coneMass hd m Q H p} := by
  obtain ⟨a, ha, -, L, hL, -⟩ := exists_witness_aL hd Q m hm hloc hcov μ H hH hpos
  exact ⟨a, ha, lt_of_lt_of_le hL (measure_mono fun p hp => hp.1)⟩

end LocalMeasureNonexistence.Cone
