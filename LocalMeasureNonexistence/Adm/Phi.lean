import LocalMeasureNonexistence.Defs.Scale
import LocalMeasureNonexistence.Adm.Basic
import LocalMeasureNonexistence.RepIndep.Main
import HigherDimLQGMetric.Modulus.Tilt

/-!
# ADM-PHI: the field `Φ_{·,C}` of (12) is admissible on `D*` (packet P-LM-ADM-PHI)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 307–309: the field (12)
`Φ_{ω,c} = H_ω + c + Q log(1/|x|)` on `D* = ℝ^d ∖ {0}`; l. 311–312: "this is admissible on `D*`: its singular term is a
smooth local Cameron–Martin shift"; l. 360–361: with `C` an independent standard normal, "on `V`, the laws of `Φ_{ω,C}`
and `X` are equivalent"). Plan `planning/PACKETS-LM.md`, card ADM-PHI; the two headlines are copied byte-for-byte from
the normative probe `planning/drafts/PLAN-LM/Probe.lean` (l. 238–241, 244–249).

Graph nodes closed here (see the docstrings):
* `LM:eq12` — `measurable_Phi` (the obligation of the definition (12): `(ω, c) ↦ Φ_{ω,c}` is measurable into `𝒟'(D*)`).
* `LM:prop4.1#phiC-admissible` — `map_restrict_Phi_ac` (`Law(Φ_{·,C}|_V) ∼ Law(Ĥ|_V)` for every open `V` with compact
  closure avoiding `0`) and `isAdmissible_Phi` (admissibility on `D*`).
* `LM:s4-phi-admissible` — `isAdmissible_Phi`, proved for random `C ∼ N(0,1)` on `P ⊗ N(0,1)` (contract GCR C4), not for
  fixed `c`.

Route (route GCR B1: `repIndep` replaces the stationary field `X`): for a whole-space LGF `H` on `(Ω, P)`, the field
`(ω, c) ↦ H_ω + c` under `P ⊗ N(0,1)` has law `∼ hatHLaw` (`repIndep_main`, with `C = snd` independent of `H ∘ fst` by
Mathlib `indepFun_prod`). On `V ⋐ D*`, `Q log(1/|x|)` agrees with a smooth compactly supported Cameron–Martin shift `F`
(ADM `exists_cutoff_mul_isCMBounded`), and `hatHLaw.map (· + F) ∼ hatHLaw` (ADM `hatHLaw_map_addFun_ac`); restricting to
`V` is a pushforward.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Adm

variable {d : ℕ}

/-! ### Measurability of `Φ` (`LM:eq12`) -/

/-- **`(ω, c) ↦ Φ_{ω,c}` is measurable into `𝒟'(D*)`** (`LM:eq12`, contract `lm.eq12`; LM l. 307–309, the implicit
obligation of the definition (12), used at l. 319–325): for every measurable random distribution `H`. -/
theorem measurable_Phi (hd : 2 ≤ d) (Q : ℝ) {Ω : Type*} [MeasurableSpace Ω] {H : Ω → DistRd d}
    (hH : Measurable H) : Measurable (Phi hd Q H) :=
  (measurable_restrictTo _).comp
    (((hH.comp measurable_fst).addConst measurable_snd).add_const
      (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))))

/-! ### The field `H_ω + c` on `P ⊗ N(0,1)` -/

/-- `ω ↦ H_ω` read on the product space `Ω × ℝ` is again a whole-space LGF (the law of its mean-zero pairings is
unchanged; library `w3b_isWholeSpaceLGF_of_map_pairProc_eq`). -/
theorem isWholeSpaceLGF_comp_fst_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → DistRd d}
    (hH : IsWholeSpaceLGF H P) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsWholeSpaceLGF (fun p : Ω × ℝ => H p.1) (P.prod ν) := by
  refine w3b_isWholeSpaceLGF_of_map_pairProc_eq hH (hH.measurable.comp measurable_fst) ?_
  have e : pairProc (fun p : Ω × ℝ => H p.1) = pairProc H ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (measurable_pairProc hH.measurable) measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul]

/-- **`Law(H + C) ∼ hatHLaw` on the product space** (RI `repIndep_main` with `C = snd ∼ N(0,1)` independent of
`H ∘ fst`; LM l. 360–361 "where `C` is an independent standard normal variable"). -/
theorem map_addConst_prod_ac (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P) :
    (P.prod (gaussianReal 0 1)).map (fun p => addConst (H p.1) p.2) ≪ hatHLaw d hd ∧
      hatHLaw d hd ≪ (P.prod (gaussianReal 0 1)).map (fun p => addConst (H p.1) p.2) := by
  have hClaw : (P.prod (gaussianReal 0 1)).map (fun p : Ω × ℝ => p.2) = gaussianReal 0 1 := by
    rw [show (fun p : Ω × ℝ => p.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : IndepFun (fun p : Ω × ℝ => H p.1) (fun p : Ω × ℝ => p.2) (P.prod (gaussianReal 0 1)) :=
    indepFun_prod (Y := id) hH.measurable measurable_id
  exact RepIndep.repIndep_main d hd (P.prod (gaussianReal 0 1)) (fun p => H p.1) (fun p => p.2)
    (isWholeSpaceLGF_comp_fst_prod hH _) measurable_snd hClaw hind

/-! ### The logarithmic singularity away from `0` is a smooth Cameron–Martin shift -/

/-- `x ↦ -Q log|x|` is smooth on `ℝ^d ∖ {0}`. -/
theorem contDiffOn_logIns_zero (Q : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (GMCTilings.logIns Q (0 : Rd d)) ({0}ᶜ : Set (Rd d)) := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd d => ‖y - 0‖) x := by
    simp only [sub_zero]
    exact contDiffAt_norm ℝ hx0
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log ‖x - 0‖ :=
    Real.contDiffAt_log.2 (by simpa using hx0)
  exact (contDiffAt_const.mul (hl.comp x hn)).neg

/-- On an open `V` whose closure is compact and avoids `0`, the distribution `Q log(1/|x|)` restricted to `V` is a
Cameron–Martin shift: it is `F|_V` for a continuous, `IsCMBounded` `F` (a smooth cutoff of `-Q log|x|` near `closure V`;
ADM `exists_cutoff_mul_isCMBounded`). -/
theorem exists_isCMBounded_restrictTo_logIns (hd : 2 ≤ d) (Q : ℝ) (V : TopologicalSpace.Opens (Rd d))
    (hVc : IsCompact (closure (V : Set (Rd d)))) (hV0 : (0 : Rd d) ∉ closure (V : Set (Rd d))) :
    ∃ (F : C(Rd d, ℝ)) (C : ℝ), IsCMBounded F C ∧
      restrictTo V (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) = restrictTo V (ofCont F) := by
  have hKO : closure (V : Set (Rd d)) ⊆ ({0}ᶜ : Set (Rd d)) := fun y hy h0 => hV0 (by
    rw [mem_singleton_iff] at h0; rwa [h0] at hy)
  obtain ⟨χ, -, -, -, -, ⟨W, -, hKW, hχW⟩, hprod, -, C, -, hCM⟩ :=
    exists_cutoff_mul_isCMBounded (by omega) hVc isOpen_compl_singleton hKO (contDiffOn_logIns_zero Q)
  let F : C(Rd d, ℝ) := ⟨fun x => χ x * GMCTilings.logIns Q (0 : Rd d) x, hprod.continuous⟩
  refine ⟨F, C, hCM, ?_⟩
  have hf := GMCTilings.locallyIntegrable_logIns (by omega : 1 ≤ d) Q (0 : Rd d)
  ext φ
  rw [restrictTo_ofCont_apply, restrictTo_apply, GMCTilings.distOfFun_apply hf]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [testIncl_apply]
  by_cases hx : x ∈ (V : Set (Rd d))
  · have h1 : χ x = 1 := hχW x (hKW (subset_closure hx))
    show φ x * GMCTilings.logIns Q 0 x = φ x * (χ x * GMCTilings.logIns Q 0 x)
    rw [h1, one_mul]
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
    rw [h0, zero_mul, zero_mul]

/-! ### Headlines -/

/-- ADM-PHI: on an open `V ⋐ D*`, `Law(Φ_{·,C}|_V) ∼ hatHLaw|_V`.

Closes `LM:prop4.1#phiC-admissible` (contract `lm.prop4.1#phiC-admissible`, LM l. 360–361: "On `V`, the laws of
`Φ_{ω,C}` and `X` are equivalent", for every relatively compact open `W` with `W̄ ⊂ D*`; the reference law is `hatHLaw`
by route GCR B1) together with `isAdmissible_Phi`. -/
theorem map_restrict_Phi_ac (hd : 2 ≤ d) (Q : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P) (V : TopologicalSpace.Opens (Rd d))
    (hVD : V ≤ (dstar hd).1) (hVc : IsCompact (closure (V : Set (Rd d)))) (hV0 : (0 : Rd d) ∉ closure (V : Set (Rd d))) :
    (P.prod (gaussianReal 0 1)).map (fun p => restrictOn hVD (Phi hd Q H p)) ≪ (hatHLaw d hd).map (restrictTo V) ∧
      (hatHLaw d hd).map (restrictTo V) ≪ (P.prod (gaussianReal 0 1)).map (fun p => restrictOn hVD (Phi hd Q H p)) := by
  obtain ⟨F, C, hCM, hFV⟩ := exists_isCMBounded_restrictTo_logIns hd Q V hVc hV0
  set μ : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1) with hμ
  set A : Ω × ℝ → DistRd d := fun p => addConst (H p.1) p.2 with hA
  have hAm : Measurable A := (hH.measurable.comp measurable_fst).addConst measurable_snd
  have hSm : Measurable fun g : DistRd d => addFun g F := measurable_addFun_left F
  have hRm : Measurable (restrictTo (d := d) V) := measurable_restrictTo V
  obtain ⟨h1, h2⟩ := map_addConst_prod_ac hd P H hH
  obtain ⟨c1, c2⟩ := hatHLaw_map_addFun_ac hd F hCM
  -- `Φ_{ω,c}|_V = (H_ω + c + F)|_V`
  have hlaw : μ.map (fun p => restrictOn hVD (Phi hd Q H p)) =
      ((μ.map A).map fun g => addFun g F).map (restrictTo V) := by
    rw [Measure.map_map hSm hAm, Measure.map_map hRm (hSm.comp hAm)]
    congr 1
    funext p
    show restrictOn hVD (restrictTo (dstar hd).1
        (addConst (H p.1) p.2 + GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d)))) =
      restrictTo V (addFun (addConst (H p.1) p.2) F)
    rw [restrictOn_restrictTo, addFun, restrictTo_add, restrictTo_add, hFV]
  rw [hlaw]
  exact ⟨((h1.map hSm).trans c1).map hRm, (c2.trans (h2.map hSm)).map hRm⟩

/-- ADM-PHI (B4.2/B4.3, `LM:s4-phi-admissible`, `LM:prop4.1#phiC-admissible`): with `C ∼ N(0,1)` independent of an
LGF `H`, the field `Φ_{·,C}` is admissible on `D*`.

Closes `LM:s4-phi-admissible` (contract `lm.s4-phi-admissible`, LM l. 311–312; contract GCR C4: proved for random
`C ∼ N(0,1)` on `P ⊗ N(0,1)` instead of fixed `c`) and, with `map_restrict_Phi_ac`, `LM:prop4.1#phiC-admissible`
(LM l. 360–361). The neighbourhood of `x ≠ 0` is the ball `B(x, |x|/2)`. -/
theorem isAdmissible_Phi (hd : 2 ≤ d) (Q : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P) :
    IsAdmissible hd (dstar hd).1 (P.prod (gaussianReal 0 1)) (Phi hd Q H) := by
  refine ⟨measurable_Phi hd Q hH.measurable, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := hx
  have hr : 0 < ‖x‖ / 2 := by have := norm_pos_iff.2 hx0; linarith
  let V : TopologicalSpace.Opens (Rd d) := ⟨ball x (‖x‖ / 2), isOpen_ball⟩
  have hcl : closure (V : Set (Rd d)) ⊆ closedBall x (‖x‖ / 2) := closure_ball_subset_closedBall
  have hne : ∀ y ∈ closedBall x (‖x‖ / 2), y ≠ 0 := by
    intro y hy h0
    rw [h0, mem_closedBall, dist_zero_left] at hy
    linarith
  have hVD : V ≤ (dstar hd).1 := fun y hy => hne y (ball_subset_closedBall hy)
  have hVc : IsCompact (closure (V : Set (Rd d))) :=
    (isCompact_closedBall x (‖x‖ / 2)).of_isClosed_subset isClosed_closure hcl
  have hV0 : (0 : Rd d) ∉ closure (V : Set (Rd d)) := fun h => hne 0 (hcl h) rfl
  refine ⟨V, hVD, mem_ball_self hr, hVc, fun y hy => hne y (hcl hy), ?_⟩
  exact (map_restrict_Phi_ac hd Q P H hH V hVD hVc hV0).1

end LocalMeasureNonexistence.Adm
