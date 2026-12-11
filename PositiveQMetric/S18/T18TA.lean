import PositiveQMetric.S18.T18PDa
import HigherDimLQGMetric.WNSplit.Split
import HigherDimLQGMetric.WNSplit.LawUnique

/-!
# T18-TA: Lemma 13.28 at the trial radius — the trial-amplification hypotheses

Target (packet T18-TA): the hypotheses of `capped_levels_transport_canonical` (S18), for every
canonical pair at every centre, so that `t18pda_trialRadiusMarks_of_trials` (S18/T18PDa) gives
Lemma 13.28's marginal bound at the trial radius (`T18PDaTrialRadiusMarks`).

**Finding F1 (the typed form of `hind`).** `capped_levels_transport_canonical` asks the fine
trial events `Wfine j b i` to be events *of the field* (`Set (Distribution p.d)`) that are
independent under the field law `i11Law p`. The paper's fine blocks (Lemma 13.28's proof, text
lines 4130–4136: "Split the field at scale L times the trial radius … Fine fields in disjoint
enlarged footprints are independent") are functions of the white noise: the field is the sum of
the fine field and an independent coarse field, and the fine field is not a function of the sum.
So the paper's argument produces independent events on the noise space, not field events.
Repair (Layer 1): the **coupling form** — the trial events live on any probability space
`(Ω, P)` carrying fields `X : Ω → Distribution p.d` with law `i11Law p`; the capped event,
Lemma 13.30's strict witness and the working event stay on the field side
(`t18ta_goodLevels_of_coupling`).

**Layer 2** discharges, with no input, the probabilistic hypotheses on the white-noise split of
HigherDimLQGMetric (`whiteNoiseSplit`, `normalizedLawUnique`, `normLGFLaw_spec_holds`): the law
of the normalized split field (`t18ta_wn_law`), the class of the fine field
(`t18ta_fine_isLGFPlusCont`), independence of fine-local events in disjoint enlarged balls
(`t18ta_iIndepSet_of_split`); the uniform coarse-oscillation bound is used in Layer 3.

**Layer 3** (`t18ta_goodLevels`, `t18ta_trialRadiusMarks`, `t18ta_marginalBound`) assembles the
trial count, the placement of the trials on a line, the oscillation and exceptional events and
the union bounds. The one named hypothesis is `T18TATrialWitnessInputOn` = Lemma 13.30 on the
field side (`T18TALemma1330On`) + simultaneous Weyl scaling with locality on every split
(`T18TAFineTransferOn`, no working event) + Proposition 13.19's restoration on the field side
(`T18TARestorationOn`). It is stated for a set `T` of reverse thresholds: the record's whole
range (`T18TATrialWitnessInput`), one threshold (`t18ta_goodLevelsAt`, the `b₂`-indexed record of
T18-PDa's F1 repair) or the bottom threshold when `C/c* > 2` (`t18ta_trialRadiusMarks_bottom`).
It is inhabited (`t18ta_input_true`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-! ## Layer 1: the coupling form of the trial-radius transport -/

/-- Pull a null-measurable field event back along a coupling field with law `i11Law p`. -/
theorem t18ta_map_apply {p : Parameters} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distribution p.d} (hX : AEMeasurable X P) (hlaw : P.map X = i11Law p)
    {S : Set (Distribution p.d)} (hS : NullMeasurableSet S (i11Law p)) :
    i11Law p S = P (X ⁻¹' S) := by
  rw [← hlaw]
  exact Measure.map_apply₀ hX (by rw [hlaw]; exact hS)

/-- **Lemma 13.28 at the trial radius, coupling form.** For every threshold `b₂` of a set `T`
(the record's range gives `T18PDaTrialRadiusMarks`; one threshold gives the per-threshold form),
capped good level `j` and centre `z`, trial events on a coupling `(Ω, P, X b₂ z j)` of the field
law give the marginal bound `T18PDaTrialRadiusMarks`:
* Lemma 13.30 on the field side: the capped event at each trial centre is covered by a
  null-measurable strict witness `SW` and two failures of probability `≤ pRev/8`;
* simultaneous Weyl scaling: `X⁻¹ SW ∩ O' ⊆ Wfine`, `P(O'ᶜ) ≤ 3pRev/8`;
* fine blocks: `Wfine` measurable and independent over the trials under `P`;
* restoration: `Wfine ∩ O ⊆ X⁻¹ {Work · z (j+σ)}`, `P(Oᶜ) ≤ q₀/(2n)`;
* the trial count `(1 - 3pRev/8)^n ≤ q₀/2`. -/
theorem t18ta_goodLevels_of_coupling (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (T : Set ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ z J, NullMeasurableSet {h | Work h z J} (i11Law p)) (σ : ℤ) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Space p.d → ℤ → Ω → Distribution p.d)
    (hXm : ∀ b₂ z j, AEMeasurable (X b₂ z j) P) (hXlaw : ∀ b₂ z j, P.map (X b₂ z j) = i11Law p)
    (zc : ℝ → Space p.d → ℤ → Fin n → Space p.d)
    (SW B₁ B₂ : ℝ → Space p.d → ℤ → Fin n → Set (Distribution p.d))
    (Wfine O O' : ℝ → Space p.d → ℤ → Fin n → Set Ω)
    (hSW : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      NullMeasurableSet (SW b₂ z j i) (i11Law p))
    (hB₁ : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      i11Law p (B₁ b₂ z j i) ≤ ENNReal.ofReal (pRev / 8))
    (hB₂ : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      i11Law p (B₂ b₂ z j i) ≤ ENNReal.ofReal (pRev / 8))
    (h1330 : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      s18CappedEvent p E D c (zc b₂ z j i) ((64 : ℝ) ^ j) b₂ ARev ⊆
        SW b₂ z j i ∪ B₁ b₂ z j i ∪ B₂ b₂ z j i)
    (hO' : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      P (O' b₂ z j i)ᶜ ≤ ENNReal.ofReal (3 * pRev / 8))
    (hweyl : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      X b₂ z j ⁻¹' SW b₂ z j i ∩ O' b₂ z j i ⊆ Wfine b₂ z j i)
    (hmeas : ∀ b₂ z j i, MeasurableSet (Wfine b₂ z j i))
    (hind : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      iIndepSet (Wfine b₂ z j) P)
    (hO : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      P (O b₂ z j i)ᶜ ≤ ENNReal.ofReal (q₀ / (2 * n)))
    (hrestore : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ i, Wfine b₂ z j i ∩ O b₂ z j i ⊆ X b₂ z j ⁻¹' {h | Work h z (j + σ)})
    (htrials : (1 - 3 * pRev / 8) ^ n ≤ q₀ / 2) :
    ∀ b₂ ∈ T, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, j + σ ∈ t18pdbGoodLevels p q₀ Work := by
  intro b₂ hb j hj z
  have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  -- Lemma 13.30's count on the field side
  have hfull : ∀ i, ENNReal.ofReal (3 * pRev / 4) ≤ i11Law p (SW b₂ z j i) := by
    intro i
    have hcap : ENNReal.ofReal pRev ≤
        i11Law p (s18CappedEvent p E D c (zc b₂ z j i) ((64 : ℝ) ^ j) b₂ ARev) := by
      rw [s18_cappedEvent_eq_cappedProbability p hE hD c (zc b₂ z j i) hR b₂ ARev]
      exact hj
    exact witness_prob_of_capped (i11Law p) _ _ _ _ hp.le hcap (hB₁ b₂ hb z j hj i)
      (hB₂ b₂ hb z j hj i) (h1330 b₂ hb z j hj i)
  -- the strict witness on the coupling
  have hfullΩ : ∀ i, ENNReal.ofReal (3 * pRev / 4) ≤ P (X b₂ z j ⁻¹' SW b₂ z j i) := by
    intro i
    rw [← t18ta_map_apply (hXm b₂ z j) (hXlaw b₂ z j) (hSW b₂ hb z j hj i)]
    exact hfull i
  -- simultaneous Weyl scaling
  have hfine : ∀ i, ENNReal.ofReal (3 * pRev / 8) ≤ P (Wfine b₂ z j i) := by
    intro i
    have h38 : 3 * pRev / 4 / 2 = 3 * pRev / 8 := by ring
    have hO'' : P (O' b₂ z j i)ᶜ ≤ ENNReal.ofReal (3 * pRev / 4 / 2) := by
      rw [h38]; exact hO' b₂ hb z j hj i
    have := fine_witness_prob P _ _ _ (by positivity) (hfullΩ i) hO'' (hweyl b₂ hb z j hj i)
    rwa [h38] at this
  -- amplification
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hOq : ∀ i, P (O b₂ z j i)ᶜ ≤ ENNReal.ofReal (2 * q₀ / (4 * n)) := by
    intro i
    have he : 2 * q₀ / (4 * n) = q₀ / (2 * n) := by field_simp; ring
    rw [he]; exact hO b₂ hb z j hj i
  have htr : (1 - 3 * pRev / 8) ^ n ≤ 2 * q₀ / 4 := by linarith
  have hamp := protected_mark_amplification P hn (Wfine b₂ z j) (O b₂ z j)
    (fun _ => X b₂ z j ⁻¹' {h | Work h z (j + σ)}) (hmeas b₂ z j) (hind b₂ hb z j hj)
    (p := 3 * pRev / 8) (ζ := 2 * q₀) (by positivity) (by linarith) (by positivity) hfine hOq
    (hrestore b₂ hb z j hj) htr
  have hq2 : 2 * q₀ / 2 = q₀ := by ring
  rw [hq2] at hamp
  -- back to the field law
  have hinter : (⋂ _i : Fin n, (X b₂ z j ⁻¹' {h | Work h z (j + σ)})ᶜ) =
      X b₂ z j ⁻¹' {h | ¬ Work h z (j + σ)} := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Set.iInter_const]
    rfl
  rw [hinter] at hamp
  have hc : {h : Distribution p.d | ¬ Work h z (j + σ)} = {h | Work h z (j + σ)}ᶜ := rfl
  rw [hc, t18ta_map_apply (hXm b₂ z j) (hXlaw b₂ z j) (hWork z (j + σ)).compl]
  exact hamp

/-! ## Layer 2: the white-noise coupling (HigherDimLQGMetric's `whiteNoiseSplit`) -/

/-- The normalized field `h - h_1(0)`. -/
def t18taNorm {d : ℕ} (h : HigherDimLQGMetric.DistRd d) : HigherDimLQGMetric.DistRd d :=
  addConst h (-sphereAvg h 1 0)

theorem t18ta_measurable_norm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {h : Ω → HigherDimLQGMetric.DistRd d} (hh : Measurable h) :
    Measurable fun ω => t18taNorm (h ω) :=
  HigherDimLQGMetric.Measurable.addConst hh ((measurable_sphereAvg_left 1 0).comp hh).neg

/-- **The law of the coupling field.** For every whole-space LGF `h` on any probability space,
the normalized field `h - h_1(0)` has the field law `i11Law p` (`normalizedLawUnique` and the
characterization `normLGFLaw_spec_holds`). -/
theorem t18ta_wn_law (p : Parameters) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Distribution p.d) (hh : IsWholeSpaceLGF h P) :
    P.map (fun ω => t18taNorm (h ω)) = i11Law p := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨hprob, hnorm, -⟩ := normLGFLaw_spec_holds p.d hd
  have key := normalizedLawUnique hd P (normLGFLaw p.d) h id hh hnorm.1
  change P.map (fun ω => t18taNorm (h ω)) = normLGFLaw p.d
  refine key.trans ?_
  have hae : (fun x : Distribution p.d => addConst (id x) (-sphereAvg (id x) 1 0)) =ᵐ[normLGFLaw p.d]
      id := by
    filter_upwards [hnorm.2] with x hx
    have hx' : sphereAvg x 1 0 = 0 := hx
    change addConst x (-sphereAvg x 1 0) = x
    rw [hx', neg_zero, addConst_zero]
  rw [Measure.map_congr hae, Measure.map_id]

/-- The fine field of a split is LGF plus continuous (the class of the rule axioms). -/
theorem t18ta_fine_isLGFPlusCont {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → HigherDimLQGMetric.DistRd d} {g : Ω → C(HigherDimLFPP.Rd d, ℝ)} (hF : Measurable F)
    (hg : Measurable g) (hh : IsWholeSpaceLGF (fun ω => F ω + ofCont (g ω)) P) :
    IsLGFPlusCont F P := by
  refine ⟨hF, fun ω => -g ω, hg.neg, ?_⟩
  have e : (fun ω => F ω - ofCont (-g ω)) = fun ω => F ω + ofCont (g ω) := by
    funext ω
    rw [ofCont_neg, sub_neg_eq_add]
  rw [e]
  exact hh

/-- A field-local σ-algebra of a measurable field is a sub-σ-algebra. -/
theorem t18ta_fieldSigmaOn_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → HigherDimLQGMetric.DistRd d} (hF : Measurable F) (V : Set (HigherDimLFPP.Rd d)) :
    fieldSigmaOn F V ≤ (inferInstance : MeasurableSpace Ω) := by
  refine Measurable.comap_le ?_
  refine measurable_pi_iff.mpr fun ψ => ?_
  exact (measurable_distOn_apply ψ.1).comp hF

/-- **Independence of fine blocks.** Events read from the fine field in balls whose
`Rk·b`-enlargements are pairwise disjoint are independent (`whiteNoiseSplit`'s finite range
and independence clauses). -/
theorem t18ta_iIndepSet_of_split {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (𝒢 : Set (HigherDimLFPP.Rd d) → ℝ → MeasurableSpace Ω) (Rk b : ℝ)
    (F : Ω → HigherDimLQGMetric.DistRd d)
    (hrange : ∀ (w : HigherDimLFPP.Rd d) (ρ : ℝ), 0 < ρ →
      fieldSigmaOn F (Metric.ball w ρ) ≤ 𝒢 (Metric.ball w (ρ + Rk * b)) b)
    (hindep : ∀ (n : ℕ) (S : Fin n → Set (HigherDimLFPP.Rd d)),
      Pairwise (fun i j => Disjoint (S i) (S j)) → iIndep (fun i => 𝒢 (S i) b) P)
    {n : ℕ} (x : Fin n → HigherDimLFPP.Rd d) {ρ : ℝ} (hρ : 0 < ρ)
    (hdisj : Pairwise fun i j =>
      Disjoint (Metric.ball (x i) (ρ + Rk * b)) (Metric.ball (x j) (ρ + Rk * b)))
    (A : Fin n → Set Ω) (hA : ∀ i, MeasurableSet[fieldSigmaOn F (Metric.ball (x i) ρ)] (A i)) :
    iIndepSet A P := by
  show iIndep (fun i => MeasurableSpace.generateFrom {A i}) P
  refine iIndep_of_iIndep_of_le
    (hindep n (fun i => Metric.ball (x i) (ρ + Rk * b)) hdisj) fun i => ?_
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact hrange (x i) ρ hρ _ (hA i)

/-! ## Layer 3: the assembly -/

/-- The coarse-oscillation-good event of a coarse field on a ball. -/
def t18taOscGood {d : ℕ} {Ω : Type*} (g : Ω → C(HigherDimLFPP.Rd d, ℝ))
    (w : HigherDimLFPP.Rd d) (ρ δ : ℝ) : Set Ω :=
  {ω | ∀ x ∈ Metric.ball w ρ, ∀ y ∈ Metric.ball w ρ, |g ω x - g ω y| ≤ δ}

theorem t18ta_oscGood_compl {d : ℕ} {Ω : Type*} (g : Ω → C(HigherDimLFPP.Rd d, ℝ))
    (w : HigherDimLFPP.Rd d) (ρ δ : ℝ) :
    (t18taOscGood g w ρ δ)ᶜ =
      {ω | ∃ x ∈ Metric.ball w ρ, ∃ y ∈ Metric.ball w ρ, δ < |g ω x - g ω y|} := by
  ext ω
  simp only [t18taOscGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]

/-- Trial centres on a line through `z`: `x_i = z + (2ρ i) • e` (`‖e‖ = 1`) lie within `2ρn` of
`z`, and their `ρ`-balls are pairwise disjoint. -/
theorem t18ta_line_placement {d : ℕ} {e : Space d} (he : ‖e‖ = 1) {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : Space d) :
    (∀ i : Fin n, ‖(z + (2 * ρ * ((i : ℕ) : ℝ)) • e) - z‖ ≤ 2 * ρ * n) ∧
      Pairwise fun i k : Fin n => Disjoint (Metric.ball (z + (2 * ρ * ((i : ℕ) : ℝ)) • e) ρ)
        (Metric.ball (z + (2 * ρ * ((k : ℕ) : ℝ)) • e) ρ) := by
  constructor
  · intro i
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    nlinarith
  · intro i k hik
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
      Real.norm_eq_abs, ← mul_sub]
    have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
    have h1 : 1 ≤ |((i : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ρ)]
    nlinarith

/-- **Lemma 13.30 on the field side** (`capped_levels_transport_canonical`'s `h1330`, `hB₁`, `hB₂`
at every centre `x`): for `b₂ ∈ T` and every capped good level `j`, the reverse capped event at
`x` (radius `64^j`, threshold `b₂`, cap `ARev`) is covered by a null-measurable strict witness
`SW b₂ x j` and two failures of probability `≤ pRev/8`. -/
def T18TALemma1330On (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ) (T : Set ℝ)
    (SW B₁ B₂ : ℝ → Space p.d → ℤ → Set (Distribution p.d)) : Prop :=
  ∀ b₂ ∈ T, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ x : Space p.d,
    NullMeasurableSet (SW b₂ x j) (i11Law p) ∧
    i11Law p (B₁ b₂ x j) ≤ ENNReal.ofReal (pRev / 8) ∧
    i11Law p (B₂ b₂ x j) ≤ ENNReal.ofReal (pRev / 8) ∧
    s18CappedEvent p E D c x ((64 : ℝ) ^ j) b₂ ARev ⊆ SW b₂ x j ∪ B₁ b₂ x j ∪ B₂ b₂ x j

/-- **Simultaneous Weyl scaling with locality** (Lemma 13.28's proof, "a strict full-field
witness yields a relaxed fine-field witness except on the small coarse-oscillation event";
"restoring the coarse fields uses only the retained strict reserves"): for every `η > 0` there is
an oscillation tolerance `δ > 0` such that for every split `h = F + g` of a whole-space LGF into a
field `F` and a continuous field `g`, every `b₂ ∈ T`, capped good level `j` and centre `x`, there
are an event `Wf` of `F` on the footprint `B(x, 5κ·64^j)` and an event `Bad` of probability
`≤ η` with
* `X ∈ SW` and oscillation of `g` at most `δ` on the footprint give `Wf`, off `Bad`;
* `Wf` and oscillation at most `δ` give the relaxed full witness `X ∈ RW`, off `Bad`;
where `X = h - h_1(0)` is the normalized field. The working event does not occur. -/
def T18TAFineTransferOn (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ) (T : Set ℝ)
    (κ : ℝ) (SW RW : ℝ → Space p.d → ℤ → Set (Distribution p.d)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Ω → Distribution p.d) (g : Ω → C(Space p.d, ℝ)),
      Measurable F → Measurable g → IsWholeSpaceLGF (fun ω => F ω + ofCont (g ω)) P →
    ∀ b₂ ∈ T, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ x : Space p.d,
    ∃ Wf Bad : Set Ω,
      MeasurableSet[fieldSigmaOn F (Metric.ball x (5 * (κ * (64 : ℝ) ^ j)))] Wf ∧
      P Bad ≤ ENNReal.ofReal η ∧
      (fun ω => t18taNorm (F ω + ofCont (g ω))) ⁻¹' SW b₂ x j ∩
          t18taOscGood g x (5 * (κ * (64 : ℝ) ^ j)) δ ⊆ Wf ∪ Bad ∧
      Wf ∩ t18taOscGood g x (5 * (κ * (64 : ℝ) ^ j)) δ ⊆
          (fun ω => t18taNorm (F ω + ofCont (g ω))) ⁻¹' RW b₂ x j ∪ Bad

/-- **Restoration on the field side** (Proposition 13.19 run with strict reserves at the trial
radius: "Every prescribed interior box therefore contains a protected mark"): for every `η > 0`
there is a microscopic threshold `σR` such that for every shift `σ ≥ σR`, every `b₂ ∈ T`, capped
good level `j`, target centre `z` and trial centre `x` within `θ·64^{j+σ}` of `z`, a relaxed full
witness at `x` gives the working event `Work σ · z (j+σ)` outside field probability `≤ η`. -/
def T18TARestorationOn (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ) (T : Set ℝ)
    (θ : ℝ) (RW : ℝ → Space p.d → ℤ → Set (Distribution p.d))
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ σR : ℤ, ∀ σ : ℤ, σR ≤ σ →
    ∀ b₂ ∈ T, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
      ‖x - z‖ ≤ θ * (64 : ℝ) ^ (j + σ) →
      i11Law p (RW b₂ x j ∩ {h | ¬ Work σ h z (j + σ)}) ≤ ENNReal.ofReal η

/-- **The trial-witness input** (the one named hypothesis of T18-TA): a footprint factor `κ > 0`,
an admission factor `θ > 0`, field events `SW, B₁, B₂, RW` with Lemma 13.30
(`T18TALemma1330On`), simultaneous Weyl scaling with locality (`T18TAFineTransferOn`) and
restoration (`T18TARestorationOn`). -/
def T18TATrialWitnessInputOn (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (T : Set ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop) : Prop :=
  ∃ (κ θ : ℝ) (SW B₁ B₂ RW : ℝ → Space p.d → ℤ → Set (Distribution p.d)), 0 < κ ∧ 0 < θ ∧
    T18TALemma1330On p D E c ARev pRev T SW B₁ B₂ ∧
    T18TAFineTransferOn p D E c ARev pRev T κ SW RW ∧
    T18TARestorationOn p D E c ARev pRev T θ RW Work

/-- **T18-TA: Lemma 13.28's marginal bound at the trial radius, on a set `T` of thresholds.** For
canonical `D, E`, from the trial-witness input alone (independence of the fine blocks, the
coarse-oscillation tails and the law of the coupling field are proved here from
`whiteNoiseSplit` and `normalizedLawUnique`), for every microscopic shift `σ` beyond a threshold
the working events at the shifted capped good levels of every `b₂ ∈ T` fail with probability
`≤ q₀` at every centre. -/
theorem t18ta_goodLevels (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (T : Set ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInputOn p D E c ARev pRev T Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ b₂ ∈ T, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      j + σ ∈ t18pdbGoodLevels p q₀ (Work σ) := by
  obtain ⟨κ, θ, SW, B₁, B₂, RW, hκ, hθ, hL1330, htrans, hrestF⟩ := H
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hd0 : 0 < p.d := by omega
  -- the number of trials
  obtain ⟨n, hn, htr⟩ := exists_trials (p := 3 * pRev / 8) (ζ := 2 * q₀) (by positivity)
    (by linarith) (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set η : ℝ := min (q₀ / (6 * n)) (pRev / 8) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ q₀ / (6 * n) := min_le_left _ _
  have hη2 : η ≤ pRev / 8 := min_le_right _ _
  -- the oscillation tolerance and the microscopic threshold, then the split and its ratio `L`
  obtain ⟨δ, hδ, hrest⟩ := htrans η hη
  obtain ⟨σR, hrestR⟩ := hrestF η hη
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝒢, Rk, F, g, hRk, hwhole, hrange, hindep, hosc⟩ := whiteNoiseSplit hd
  obtain ⟨L₀, hL₀, hoscL⟩ := hosc η δ hη hδ
  set L : ℝ := max L₀ 1 with hLdef
  have hL : L₀ ≤ L := le_max_left _ _
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the placement and the microscopic threshold
  have : Nonempty (Fin p.d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space p.d) zero_le_one
  set A : ℝ := (5 + Rk * L) * κ with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨σ₁, hσ₁⟩ := pow_unbounded_of_one_lt (2 * A * n / θ) (by norm_num : (1 : ℝ) < 64)
  refine ⟨max σR σ₁, fun σ hσ => ?_⟩
  have hσR : σR ≤ σ := le_trans (le_max_left _ _) hσ
  have hσ1 : ((σ₁ : ℕ) : ℤ) ≤ σ := le_trans (le_max_right _ _) hσ
  have h64σ : 2 * A * n / θ ≤ (64 : ℝ) ^ σ := by
    refine hσ₁.le.trans ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hσ1
  -- scales at level `j`
  let s : ℤ → ℝ := fun j => κ * (64 : ℝ) ^ j
  let b : ℤ → ℝ := fun j => L * s j
  let ρ' : ℤ → ℝ := fun j => 5 * s j + Rk * b j
  have hs : ∀ j, 0 < s j := fun j => mul_pos hκ (zpow_pos (by norm_num) j)
  have hb : ∀ j, 0 < b j := fun j => mul_pos hLpos (hs j)
  have hρ' : ∀ j, 0 ≤ ρ' j := fun j => by
    have := hs j; have := hb j; dsimp only [ρ']; positivity
  have hρ'A : ∀ j, ρ' j = A * (64 : ℝ) ^ j := fun j => by
    simp only [ρ', b, s, hAdef]; ring
  let X : ℝ → Space p.d → ℤ → Ω₀ → Distribution p.d :=
    fun _ _ j ω => t18taNorm (F (b j) ω + ofCont (g (b j) ω))
  let zc : ℝ → Space p.d → ℤ → Fin n → Space p.d :=
    fun _ z j i => z + (2 * ρ' j * ((i : ℕ) : ℝ)) • e
  have hzc : ∀ b₂ z j i, ‖zc b₂ z j i - z‖ ≤ θ * (64 : ℝ) ^ (j + σ) := by
    intro b₂ z j i
    refine ((t18ta_line_placement he (hρ' j) z).1 i).trans ?_
    rw [hρ'A, zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
    have h64j : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have : 2 * A * n ≤ θ * (64 : ℝ) ^ σ := by
      have := (div_le_iff₀ hθ).1 h64σ; linarith
    nlinarith
  -- the fine and exceptional events of the input, at every trial
  have hex : ∀ (b₂ : ℝ) (z : Space p.d) (j : ℤ) (i : Fin n), ∃ Wf Bad : Set Ω₀,
      MeasurableSet Wf ∧ (b₂ ∈ T → j ∈ t18pdaCapLevels p D E c ARev pRev b₂ →
        MeasurableSet[fieldSigmaOn (F (b j)) (Metric.ball (zc b₂ z j i) (5 * s j))] Wf ∧
        P₀ Bad ≤ ENNReal.ofReal (2 * η) ∧
        X b₂ z j ⁻¹' SW b₂ (zc b₂ z j i) j ∩ t18taOscGood (g (b j)) (zc b₂ z j i) (5 * s j) δ ⊆
          Wf ∪ Bad ∧
        Wf ∩ t18taOscGood (g (b j)) (zc b₂ z j i) (5 * s j) δ ⊆
          X b₂ z j ⁻¹' {h | Work σ h z (j + σ)} ∪ Bad) := by
    intro b₂ z j i
    by_cases hcond : b₂ ∈ T ∧ j ∈ t18pdaCapLevels p D E c ARev pRev b₂
    · obtain ⟨hF, hg, hFg⟩ := hwhole (b j) (hb j)
      obtain ⟨Wf, Bad, h1, h2, h3, h4⟩ := hrest Ω₀ P₀ (F (b j)) (g (b j)) hF hg hFg b₂
        hcond.1 j hcond.2 (zc b₂ z j i)
      -- the restoration failure, pulled back along the coupling field
      let Rf : Set (Distribution p.d) := RW b₂ (zc b₂ z j i) j ∩ {h | ¬ Work σ h z (j + σ)}
      have hRf : P₀ (X b₂ z j ⁻¹' Rf) ≤ ENNReal.ofReal η := by
        refine (Measure.le_map_apply
          (t18ta_measurable_norm hFg.measurable).aemeasurable Rf).trans ?_
        rw [t18ta_wn_law p P₀ _ hFg]
        exact hrestR σ hσR b₂ hcond.1 j hcond.2 z (zc b₂ z j i) (hzc b₂ z j i)
      refine ⟨Wf, Bad ∪ X b₂ z j ⁻¹' Rf, t18ta_fieldSigmaOn_le hF _ _ h1, fun _ _ =>
        ⟨h1, ?_, fun ω hω => ?_, fun ω hω => ?_⟩⟩
      · calc P₀ (Bad ∪ X b₂ z j ⁻¹' Rf) ≤ P₀ Bad + P₀ (X b₂ z j ⁻¹' Rf) := measure_union_le _ _
          _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add h2 hRf
          _ = ENNReal.ofReal (2 * η) := by
              rw [← ENNReal.ofReal_add hη.le hη.le]; ring_nf
      · rcases h3 hω with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases h4 hω with h | h
        · by_cases hw : Work σ (X b₂ z j ω) z (j + σ)
          · exact Or.inl hw
          · exact Or.inr (Or.inr ⟨h, hw⟩)
        · exact Or.inr (Or.inl h)
    · exact ⟨∅, ∅, MeasurableSet.empty, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  choose Wf Bad hWfm hWf using hex
  let O : ℝ → Space p.d → ℤ → Fin n → Set Ω₀ := fun b₂ z j i =>
    t18taOscGood (g (b j)) (zc b₂ z j i) (5 * s j) δ ∩ (Bad b₂ z j i)ᶜ
  have hObound : ∀ b₂ ∈ T, ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ i, P₀ (O b₂ z j i)ᶜ ≤ ENNReal.ofReal (3 * η) := by
    intro b₂ hb₂ z j hj i
    have hosc' : P₀ (t18taOscGood (g (b j)) (zc b₂ z j i) (5 * s j) δ)ᶜ ≤ ENNReal.ofReal η := by
      rw [t18ta_oscGood_compl]
      exact hoscL L hL (s j) (hs j) (zc b₂ z j i)
    calc P₀ (O b₂ z j i)ᶜ
        = P₀ ((t18taOscGood (g (b j)) (zc b₂ z j i) (5 * s j) δ)ᶜ ∪ Bad b₂ z j i) := by
          simp only [O, Set.compl_inter, compl_compl]
      _ ≤ P₀ (t18taOscGood (g (b j)) (zc b₂ z j i) (5 * s j) δ)ᶜ + P₀ (Bad b₂ z j i) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (2 * η) :=
          add_le_add hosc' (hWf b₂ z j i hb₂ hj).2.1
      _ = ENNReal.ofReal (3 * η) := by
          rw [← ENNReal.ofReal_add hη.le (by positivity)]; ring_nf
  refine t18ta_goodLevels_of_coupling p hD hE c hp hp1 hq₀ T (Work σ) (hWork σ) σ hn P₀ X
    (fun b₂ z j => (t18ta_measurable_norm
      (hwhole (b j) (hb j)).2.2.measurable).aemeasurable)
    (fun b₂ z j => t18ta_wn_law p P₀ _ (hwhole (b j) (hb j)).2.2) zc
    (fun b₂ z j i => SW b₂ (zc b₂ z j i) j) (fun b₂ z j i => B₁ b₂ (zc b₂ z j i) j)
    (fun b₂ z j i => B₂ b₂ (zc b₂ z j i) j) Wf O O
    (fun b₂ hb₂ z j hj i => (hL1330 b₂ hb₂ j hj (zc b₂ z j i)).1)
    (fun b₂ hb₂ z j hj i => (hL1330 b₂ hb₂ j hj (zc b₂ z j i)).2.1)
    (fun b₂ hb₂ z j hj i => (hL1330 b₂ hb₂ j hj (zc b₂ z j i)).2.2.1)
    (fun b₂ hb₂ z j hj i => (hL1330 b₂ hb₂ j hj (zc b₂ z j i)).2.2.2)
    ?_ ?_ hWfm ?_ ?_ ?_ ?_
  · -- `O'`: failure `≤ 3 pRev / 8`
    intro b₂ hb₂ z j hj i
    exact (hObound b₂ hb₂ z j hj i).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · -- simultaneous Weyl scaling
    intro b₂ hb₂ z j hj i ω ⟨hSWω, hOsc, hBad⟩
    rcases (hWf b₂ z j i hb₂ hj).2.2.1 ⟨hSWω, hOsc⟩ with h | h
    · exact h
    · exact absurd h hBad
  · -- independence of the fine blocks
    intro b₂ hb₂ z j hj
    refine t18ta_iIndepSet_of_split 𝒢 Rk (b j) (F (b j)) (hrange (b j) (hb j))
      (hindep (b j) (hb j)) (zc b₂ z j) (ρ := 5 * s j) (by have := hs j; positivity) ?_
      (Wf b₂ z j) (fun i => (hWf b₂ z j i hb₂ hj).1)
    exact (t18ta_line_placement he (hρ' j) z).2
  · -- `O`: failure `≤ q₀ / (2n)`
    intro b₂ hb₂ z j hj i
    refine (hObound b₂ hb₂ z j hj i).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 3 * η ≤ 3 * (q₀ / (6 * n)) := by linarith
    have he' : 3 * (q₀ / (6 * n)) = q₀ / (2 * n) := by field_simp; ring
    linarith
  · -- restoration
    intro b₂ hb₂ z j hj i ω ⟨hWω, hOsc, hBad⟩
    rcases (hWf b₂ z j i hb₂ hj).2.2.2 ⟨hWω, hOsc⟩ with h | h
    · exact h
    · exact absurd h hBad
  · -- the trial count
    linarith

/-- The input over the record's whole range of reverse thresholds (`T18PDaRange`). -/
def T18TATrialWitnessInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop) : Prop :=
  T18TATrialWitnessInputOn p D E c ARev pRev {b₂ | T18PDaRange p D E b₂} Work

/-- **`T18PDaTrialRadiusMarks` (Lemma 13.28 at the trial radius, the record's form)**, from the
input over the whole range. -/
theorem t18ta_trialRadiusMarks (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInput p D E c ARev pRev Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (Work σ) σ := by
  obtain ⟨σ₀, h⟩ := t18ta_goodLevels p hD hE c hp hp1 hq₀ _ Work hWork H
  exact ⟨σ₀, fun σ hσ b₂ hb j hj => h σ hσ b₂ hb j hj⟩

/-- The same for a working event that does not depend on the microscopic shift. -/
theorem t18ta_trialRadiusMarks_const (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ z J, NullMeasurableSet {h | Work h z J} (i11Law p))
    (H : T18TATrialWitnessInput p D E c ARev pRev fun _ => Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → T18PDaTrialRadiusMarks p D E c ARev pRev q₀ Work σ :=
  t18ta_trialRadiusMarks p hD hE c hp hp1 hq₀ (fun _ => Work) (fun _ => hWork) H

/-- **Part (c)'s marginal bound** (T18-PDa's interface): Proposition 13.19's marginal bound on the
minimal profile levels `t18pdaProfLevels`, for every microscopic shift beyond the threshold. -/
theorem t18ta_marginalBound (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInput p D E c ARev pRev Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDbMarginalBound p q₀ (Work σ) (t18pdaProfLevels p D E c ARev pRev σ) := by
  obtain ⟨σ₀, h⟩ := t18ta_trialRadiusMarks p hD hE c hp hp1 hq₀ Work hWork H
  exact ⟨σ₀, fun σ hσ => (t18pda_marginalBound_iff p D E c ARev pRev q₀ (Work σ) σ).2 (h σ hσ)⟩

/-- **One threshold suffices when `C/c* > 2`** (T18-PDa's `t18pda_trialRadiusMarks_iff_bottom`):
the input at the single threshold `i11Upper p E D / 2` gives `T18PDaTrialRadiusMarks`. -/
theorem t18ta_trialRadiusMarks_bottom (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (hlow : (i11Upper p D E)⁻¹ < i11Upper p E D / 2) (hpos : 0 < i11Upper p E D)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInputOn p D E c ARev pRev {i11Upper p E D / 2} Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (Work σ) σ := by
  obtain ⟨σ₀, h⟩ := t18ta_goodLevels p hD hE c hp hp1 hq₀ _ Work hWork H
  exact ⟨σ₀, fun σ hσ => (t18pda_trialRadiusMarks_iff_bottom p D E c ARev pRev q₀ (Work σ) σ
    hlow hpos).2 (h σ hσ _ rfl)⟩

/-- **The per-threshold form** (T18-PDa's finding F1 repair: the record indexed by `b₂`): the
input at one threshold `b₂` gives the marginal bound at the shifted capped good levels of `b₂`. -/
theorem t18ta_goodLevelsAt (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (b₂ : ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInputOn p D E c ARev pRev {b₂} Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      j + σ ∈ t18pdbGoodLevels p q₀ (Work σ) := by
  obtain ⟨σ₀, h⟩ := t18ta_goodLevels p hD hE c hp hp1 hq₀ _ Work hWork H
  exact ⟨σ₀, fun σ hσ => h σ hσ b₂ rfl⟩

/-- **Satisfiability (rulings Q26/Q29/Q30).** The input is inhabited: for the trivial working
event every clause holds (strict witness `univ`, no failures, fine event `univ`, no exceptional
event). So it is not refuted by a one-line case; for the real working events it is Lemma 13.30,
the simultaneous Weyl scaling with locality, and Proposition 13.19's restoration. -/
theorem t18ta_input_true (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (T : Set ℝ) : T18TATrialWitnessInputOn p D E c ARev pRev T fun _ _ _ _ => True := by
  refine ⟨1, 1, fun _ _ _ => univ, fun _ _ _ => ∅, fun _ _ _ => ∅, fun _ _ _ => univ, one_pos,
    one_pos,
    fun b₂ _ j _ x => ⟨nullMeasurableSet_univ, by simp, by simp, fun h _ => Or.inl (Or.inl trivial)⟩,
    fun η hη => ⟨1, one_pos, fun Ω _ P _ F g _ _ _ b₂ _ j _ x =>
      ⟨univ, ∅, MeasurableSet.univ, by simp, fun ω _ => Or.inl trivial,
        fun ω _ => Or.inl trivial⟩⟩,
    fun η hη => ⟨0, fun σ _ b₂ _ j _ z x _ => by simp⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.t18ta_map_apply
#print axioms PositiveQMetric.t18ta_goodLevels_of_coupling
#print axioms PositiveQMetric.t18ta_measurable_norm
#print axioms PositiveQMetric.t18ta_wn_law
#print axioms PositiveQMetric.t18ta_fine_isLGFPlusCont
#print axioms PositiveQMetric.t18ta_fieldSigmaOn_le
#print axioms PositiveQMetric.t18ta_iIndepSet_of_split
#print axioms PositiveQMetric.t18ta_oscGood_compl
#print axioms PositiveQMetric.t18ta_line_placement
#print axioms PositiveQMetric.t18ta_goodLevels
#print axioms PositiveQMetric.t18ta_trialRadiusMarks
#print axioms PositiveQMetric.t18ta_trialRadiusMarks_const
#print axioms PositiveQMetric.t18ta_marginalBound
#print axioms PositiveQMetric.t18ta_trialRadiusMarks_bottom
#print axioms PositiveQMetric.t18ta_goodLevelsAt
#print axioms PositiveQMetric.t18ta_input_true
