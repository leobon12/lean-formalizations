import AlmostSureLFPP.RulObs
import AlmostSureLFPP.StatementCheckMetric
import SupercriticalLQGUniqueness.B2.PfeAxioms.S2PatchWitness

/-!
# Step C12, third part: the Borel rule

For Borel fields `G_n : X → C(ℝ²)` the rule takes for `x : X` the internal distances of the path metrics of `G_n x` on the balls `B(0,k+1)`, their lower limits in `n`, and the limit `k → ∞` in the compact space of lsc functions on `ℂ × ℂ`; where this limit is not a metric, the Euclidean metric.
* `measurable_rule`: it is Borel (`{φ : D_φ(x,y;V) < c}` is open);
* `rule_eq`: if the infimum over `k` of the lower limits is an lsc metric `D`, then the rule gives `D`.
The construction follows `SupercriticalLQGUniqueness.B2.PfeAxioms.S2PatchWitness`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open SupercriticalLQGUniqueness (LSCFun)
open SupercriticalLQGUniqueness.B2 SupercriticalLQGUniqueness.B2.PfeAxioms
open scoped ENNReal

namespace AlmostSureLFPP.Rul
open Skel

section
variable {d : ℕ} {ψ : ℝ}

theorem isOpen_intDist_lt (hψ : 0 ≤ ψ) (V : Set (Space d)) (x y : Space d) (c : ℝ≥0∞) : IsOpen {φ : C(Space d, ℝ) | intDist (pathMet ψ φ) V x y < c} := by
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨Q, s, t, hQ, hs, ht, hQV, hlen⟩ := Jon.exists_curve hφ
  have hK : IsCompact (tr Q s t) := isCompact_Icc.image_of_continuousOn ((pathMet_isCurve_iff ψ φ Q s t).1 hQ).2
  have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (ψ * η)) * (pathMet ψ φ).len Q s t) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (ψ * 0)) * (pathMet ψ φ).len Q s t)) :=
    ENNReal.Tendsto.mul_const (((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun η : ℝ => Real.exp (ψ * η))).tendsto 0).mono_left nhdsWithin_le_nhds) (.inr hlen.ne_top)
  rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h2
  have h0 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hη'⟩ := (h0.and (h2.eventually (gt_mem_nhds hlen))).exists
  have h3 := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 φ)) _ hK) η hη
  filter_upwards [h3] with g hg
  have e : g = φ + (g - φ) := (add_sub_cancel _ _).symm
  have h4 : (pathMet ψ g).len Q s t ≤ ENNReal.ofReal (Real.exp (ψ * η)) * (pathMet ψ φ).len Q s t := by
    rw [e]
    refine Loc.len_add_le hψ _ _ hQ fun u hu => ?_
    have h5 := (hg _ ⟨u, hu, rfl⟩).le
    rw [Real.dist_eq, abs_sub_comm] at h5
    exact (le_abs_self _).trans h5
  change intDist (pathMet ψ g) V x y < c
  rw [← hs, ← ht]
  exact ((NonposCharge.Proofs.intDist_le_len (Loc.isCurve_congr hQ) fun u hu => hQV ⟨u, hu, rfl⟩).trans h4).trans_lt hη'

/-- a larger domain gives a smaller lower limit -/
theorem obs_anti (T : ℕ → ExtMetric (Space d)) {V V' : Set (Space d)} (h : V ⊆ V') (p : Space d × Space d) : obs T V' p ≤ obs T V p :=
  iSup_mono fun _ => liminf_le_liminf (Eventually.of_forall fun _ => iInf₂_mono fun _ _ => NonposCharge.Proofs.intDist_anti _ h _ _)

/-- the balls -/
def bal (d k : ℕ) : Set (Space d) := Metric.ball 0 ((k : ℝ) + 1)

theorem bal_mono {k l : ℕ} (h : k ≤ l) : bal d k ⊆ bal d l := Metric.ball_subset_ball (by have : (k : ℝ) ≤ l := by exact_mod_cast h
                                                                                          linarith)

theorem exh_bal : Exh (univ : Set (Space d)) (bal d) where
  op _ := Metric.isOpen_ball
  cpt k := ⟨_, isCompact_closedBall 0 ((k : ℝ) + 1), Metric.ball_subset_closedBall, subset_univ _⟩
  exh K hK _ := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_ge R
    exact ⟨k, hR.trans (Metric.closedBall_subset_ball (by linarith))⟩
end

/-! ### The rule on `ℂ` -/

variable {X : Type*} {ψ : ℝ}

/-- internal distances in the coordinates of `ℂ` -/
def pf (ψ : ℝ) (G : ℕ → X → C(Space 2, ℝ)) (k : ℕ) (x : X) (n : ℕ) (p : ℂ × ℂ) : EReal := ((intDist (pathMet ψ (G n x)) (bal 2 k) (planeIso p.1) (planeIso p.2) : ℝ≥0∞) : EReal)

def patch (ψ : ℝ) (G : ℕ → X → C(Space 2, ℝ)) (k : ℕ) (x : X) : LSCFun := gammaLower (pf ψ G k x)

def lim (ψ : ℝ) (G : ℕ → X → C(Space 2, ℝ)) (x : X) : LSCFun := limUnder atTop fun k => patch ψ G k x

def locus (ψ : ℝ) (G : ℕ → X → C(Space 2, ℝ)) : Set X := {x | (∃ f : LSCFun, Tendsto (fun k => patch ψ G k x) atTop (𝓝 f)) ∧ IsMetricLSCFun (lim ψ G x)}

open Classical in
/-- **the rule** -/
def rule (ψ : ℝ) (G : ℕ → X → C(Space 2, ℝ)) (x : X) : SupercriticalLQGUniqueness.LSCMetric := if h : x ∈ locus ψ G then metricOfLSCFun (lim ψ G x) h.2 else LscTop.euclideanLSCMetric

theorem ball_iso (p : ℂ × ℂ) (ρ : ℝ) (q : ℂ × ℂ) : (planeIso q.1, planeIso q.2) ∈ Metric.ball (planeIso p.1, planeIso p.2) ρ ↔ q ∈ Metric.ball p ρ := by
  rw [Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, planeIso.dist_map, planeIso.dist_map]

theorem patch_apply (ψ : ℝ) (G : ℕ → X → C(Space 2, ℝ)) (k : ℕ) (x : X) (p : ℂ × ℂ) :
    (patch ψ G k x).1 p = ((obs (fun n => pathMet ψ (G n x)) (bal 2 k) (planeIso p.1, planeIso p.2) : ℝ≥0∞) : EReal) := by
  change gammaLowerFun (pf ψ G k x) p = _
  unfold gammaLowerFun obs
  rw [coe_ennreal_iSup_eq]
  congr 1; funext j
  rw [coe_ennreal_liminf_eq]
  congr 1; funext n
  unfold ballInf pf
  simp_rw [coe_ennreal_iInf_eq]
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun q hq => iInf₂_le_of_le (planeIso q.1, planeIso q.2) ((ball_iso p _ q).2 hq) le_rfl)
  refine iInf₂_le_of_le (planeIso.symm q.1, planeIso.symm q.2) ((ball_iso p _ _).1 (by simpa using hq)) ?_
  simp only [LinearIsometryEquiv.apply_symm_apply, le_refl]

variable [MeasurableSpace X]

theorem measurable_openInf_pf (hψ : 0 ≤ ψ) {G : ℕ → X → C(Space 2, ℝ)} (hG : ∀ n, Measurable (G n)) (k n : ℕ) (O : Set (ℂ × ℂ)) : Measurable fun x => openInf (pf ψ G k x) n O := by
  refine measurable_of_Iio fun c => ?_
  have h : (fun x => openInf (pf ψ G k x) n O) ⁻¹' Iio c = G n ⁻¹' ⋃ p ∈ O, {φ | ((intDist (pathMet ψ φ) (bal 2 k) (planeIso p.1) (planeIso p.2) : ℝ≥0∞) : EReal) < c} := by
    ext x
    simp only [mem_preimage, mem_Iio, openInf, iInf_lt_iff, pf, mem_iUnion, mem_ofPred_eq]
  rw [h]
  refine hG n (IsOpen.measurableSet (isOpen_biUnion fun p _ => ?_))
  rcases le_or_gt c 0 with hc | hc
  · have : {φ : C(Space 2, ℝ) | ((intDist (pathMet ψ φ) (bal 2 k) (planeIso p.1) (planeIso p.2) : ℝ≥0∞) : EReal) < c} = ∅ := eq_empty_of_forall_notMem fun φ hφ => absurd (hφ.trans_le hc) (not_lt.2 (EReal.coe_ennreal_nonneg _))
    rw [this]; exact isOpen_empty
  · have e : ((c.toENNReal : ℝ≥0∞) : EReal) = c := EReal.coe_toENNReal hc.le
    have : {φ : C(Space 2, ℝ) | ((intDist (pathMet ψ φ) (bal 2 k) (planeIso p.1) (planeIso p.2) : ℝ≥0∞) : EReal) < c} = {φ | intDist (pathMet ψ φ) (bal 2 k) (planeIso p.1) (planeIso p.2) < c.toENNReal} := by
      ext φ
      rw [mem_ofPred_eq, mem_ofPred_eq, ← EReal.coe_ennreal_lt_coe_ennreal_iff, e]
    rw [this]; exact isOpen_intDist_lt hψ _ _ _ _

/-- **the rule is Borel** -/
theorem measurable_rule (hψ : 0 ≤ ψ) {G : ℕ → X → C(Space 2, ℝ)} (hG : ∀ n, Measurable (G n)) : Measurable (rule ψ G) := by
  classical
  let _ : MeasurableSpace LSCFun := borel LSCFun
  have _ : BorelSpace LSCFun := ⟨rfl⟩
  have h1 : ∀ k, Measurable (patch ψ G k) := fun k => measurable_gammaLower (fun x => pf ψ G k x) fun n O _ => measurable_openInf_pf hψ hG k n O
  have h2 : Measurable (lim ψ G) := LscTop.measurable_limUnder h1
  have h3 : MeasurableSet (locus ψ G) := (LscTop.measurableSet_exists_tendsto h1).inter (h2 measurableSet_isMetricLSCFun)
  rw [LscTop.measurable_iff_toLSCFun]
  have h : (fun x => (rule ψ G x).toLSCFun) = (locus ψ G).piecewise (lim ψ G) fun _ => LscTop.euclideanLSCMetric.toLSCFun := by
    funext x
    by_cases hx : x ∈ locus ψ G
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      simp only [rule, dif_pos hx]
      exact toLSCFun_metricOfLSCFun _ _
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      simp only [rule, dif_neg hx]
  rw [h]
  exact h2.piecewise h3 measurable_const

omit [MeasurableSpace X] in
/-- **the value of the rule** -/
theorem rule_eq {G : ℕ → X → C(Space 2, ℝ)} {x : X} {D : SupercriticalLQGUniqueness.LSCMetric} (h : ∀ p : ℂ × ℂ, ⨅ k, obs (fun n => pathMet ψ (G n x)) (bal 2 k) (planeIso p.1, planeIso p.2) = D p) : rule ψ G x = D := by
  classical
  have ht : Tendsto (fun k => patch ψ G k x) atTop (𝓝 D.toLSCFun) := by
    refine tendsto_lscFun_of_sandwich _ D (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop (fun k p _ _ => ?_) fun p => ?_
    · rw [patch_apply, ← h p]; exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf_le _ k)
    · have ha : Antitone fun k => obs (fun n => pathMet ψ (G n x)) (bal 2 k) (planeIso p.1, planeIso p.2) := fun k l hkl => obs_anti _ (bal_mono hkl) _
      have h1 := (continuous_coe_ennreal_ereal.tendsto _).comp (tendsto_atTop_iInf ha)
      rw [h p] at h1
      refine le_of_eq (Eq.trans ?_ h1.limsup_eq)
      congr 1; funext k; exact patch_apply _ _ _ _ _
  have hl : lim ψ G x = D.toLSCFun := ht.limUnder_eq
  have hx : x ∈ locus ψ G := ⟨⟨_, ht⟩, by rw [hl]; exact isMetricLSCFun_toLSCFun D⟩
  refine LscTop.toLSCFun_injective ?_
  simp only [rule, dif_pos hx]
  rw [toLSCFun_metricOfLSCFun, hl]

end AlmostSureLFPP.Rul
