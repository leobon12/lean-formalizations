import PositiveQMetric.S18.O1UnifPrefix
import PositiveQMetric.S18.O1UnifMono
import PositiveQMetric.S18.O1RealSplit
import PositiveQMetric.S19.Rescaling

/-!
# O1-Unif: Lemma 13.28's uniformity in level and centre — (b♭) `O1UniformProbInputAll`

Target (orchestrator addendum, after O1-Geo's faithful split `S18/O1RealSplit.lean`): `O1UniformProbInputAll p`.
At a geometry where the per-realization failure on marks ∩ scale is at most `η' ≥ 0` (`O1PerRealProbAt`), every
target `η > η'` is met at deterministic `Λ, κ > 0`, uniformly over capped levels `j` and centres `z`, after `σ ≥ σR`
and `β > 0`. Compare 4161: "The limiting strict-construction success probability is larger than the prescribed
target". `o1realsplit_uniform_of_prob` turns it into the frozen (b) `O1UniformInputAll` (`o1unif_holds`).

## The paper's route (4159–4170) and what is proved here

The paper proves the uniformity in four steps:
1. **centres** by translation invariance: canonical rules are translation covariant in law, and the recentring
   `t18wlRec` cancels the additive constant;
2. **levels** by compactness: if no finite prefix of the countable menu works, pick a bad level for each prefix,
   extract an enhanced convergent subsequence of the recentred configurations (Prop. 13.11), and rerun the
   construction on the limit configuration ("the preceding construction applies to any such compact class", 4160);
3. Lemma 13.25 transfers each finite strict limit certificate to all late approximants;
4. Lemma 13.27 gives a contradiction.

Proved here, with standard axioms only:
* Lemma 13.27 for level-dependent, null-measurable bad sets (`o1unif_finite_prefix`, `S18/O1UnifPrefix.lean`);
* the countable `(Λ, κ)` menu of AUD-SPLIT2 N2, through the monotonicity of the certified set
  (`o1unif_good_mono`, `S18/O1UnifMono.lean`);
* what (a♭) gives on its own: with measurability, deterministic `Λ, κ` meeting any `η > η'` on any **finite** set of
  capped levels at one centre (`o1unif_finite_levels`, continuity from above). This is exactly where the
  compactness of step 2 is needed: the capped levels are infinite;
* the assembly `o1unif_at` / **`o1unifP_holds`**, from three named inputs.

## The three named inputs

* `O1UnifMeasInput` — **(N1) measurability**: the bad sets `o1unifBad` are `i11Law`-null-measurable. This is the
  part of the other worker's `o1meas_certEvent_nullMeasurable` (`S18/O1Meas*.lean`) that is used here.
* `O1UnifTransInput` — **step 1**: the bad set at centre `z` has at most the probability of the bad set at
  centre `0`.
* `O1UnifCompactInput` — **steps 2–3**: Lemma 13.27's sequential hypothesis for the bad sets along the capped
  levels at centre `0`, exactly where (b♭) is asked. `O1UnifEnhancedAt` is the same input split as in the paper
  (enhanced extraction to a limit object, the construction on the limit, Lemma 13.25's persistence), and
  `o1unif_extract_of_enhanced` reduces it to `O1UnifExtractAt`.

`o1unifP_holds_centres` is a variant without step 1: the sequential input then runs over levels **and** centres.

**Caveat (recorded in the report).** In this abstract coupling form the compactness input is close to the
conclusion: any coupling of copies of the field is allowed, and the target itself yields one (for a standard Borel
field space) by aligning the bad events of the copies. Its content is the paper's construction of the coupling from
enhanced convergence, the construction on the limit, and Lemma 13.25. That is not proved here.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. What (a) gives on its own: finitely many levels -/

/-- **One level and one centre from (a♭)** (continuity from above along the menu). If the menu's bad sets at
`(σ, β, z, j)` are null-measurable and the per-realization failure is at most `η' ≥ 0`, some menu entry has
failure `≤ η` for any `η > η'`. -/
theorem o1unif_one_level {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η' : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (hG : O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G)
    {σ : ℤ} (hσ : G.σR ≤ σ) {β : ℝ} (hβ : 0 < β) {j : ℤ}
    (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) (z : Space p.d)
    (hM : ∀ n : ℕ, NullMeasurableSet
      (o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) (i11Law p))
    (hη' : 0 ≤ η') {η : ℝ} (hη : η' < η) : ∃ n : ℕ,
      i11Law p (o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) ≤
        ENNReal.ofReal η := by
  have := s19_normLGFLaw_prob p
  set s : ℕ → Set (Distribution p.d) :=
    fun n => o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n) with hs
  -- the intersection of the menu's bad sets is (a♭)'s failure set
  have hsub : (⋂ n, s n) ⊆ o1slackEvent p D E c ARev b₂ G σ β z j ∩
      {h | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ} := by
    intro h hh
    have hh' : ∀ n, h ∈ s n := mem_iInter.1 hh
    refine ⟨(hh' 0).1, fun Λ κ _ hκ hg => ?_⟩
    obtain ⟨n, hΛn, hκn⟩ := o1unif_menu_cofinal (Λ := Λ) hκ
    exact (hh' n).2 (o1unif_good_mono p D E c c₁ K₀ G.v σ j z hΛn (o1unifMenuκ_pos n) hκn hg)
  have h0 : i11Law p (⋂ n, s n) ≤ ENNReal.ofReal η' :=
    (measure_mono hsub).trans (hG σ hσ β hβ j hj z)
  have hlim := tendsto_measure_iInter_atTop (μ := i11Law p) hM
    (o1unif_menuBad_anti p D E c c₁ ARev b₂ G σ β z j) ⟨0, measure_ne_top _ _⟩
  have hlt : i11Law p (⋂ n, s n) < ENNReal.ofReal η := by
    refine lt_of_le_of_lt h0 ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hη' hη)).2 hη
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, hn.le⟩

/-- **Finitely many levels at one centre from (a♭).** For a finite set `Js` of capped levels, one menu entry has
failure `≤ η` (any `η > η'`) at every level of `Js`. The capped levels are infinite, and this is where the paper needs
the compactness of step 2. -/
theorem o1unif_finite_levels {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η' : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (hG : O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G)
    {σ : ℤ} (hσ : G.σR ≤ σ) {β : ℝ} (hβ : 0 < β) (Js : Finset ℤ)
    (hJs : ∀ j ∈ Js, j ∈ t18pdaCapLevels p D E c ARev pRev b₂) (z : Space p.d)
    (hM : ∀ j ∈ Js, ∀ n : ℕ, NullMeasurableSet
      (o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) (i11Law p))
    (hη' : 0 ≤ η') {η : ℝ} (hη : η' < η) : ∃ n : ℕ, ∀ j ∈ Js,
      i11Law p (o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) ≤
        ENNReal.ofReal η := by
  classical
  have hone : ∀ j ∈ Js, ∃ n : ℕ, i11Law p
      (o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n)) ≤ ENNReal.ofReal η :=
    fun j hj => o1unif_one_level G hG hσ hβ (hJs j hj) z (hM j hj) hη' hη
  choose! N hN using hone
  refine ⟨Js.sup N, fun j hj => le_trans (measure_mono ?_) (hN j hj)⟩
  exact o1unif_menuBad_anti p D E c c₁ ARev b₂ G σ β z j (Finset.le_sup hj)

/-! ## §2. The named inputs -/

/-- **(N1) at one input and geometry**: the bad sets are `i11Law`-null-measurable. -/
def O1UnifMeasAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    ∀ Λ κ : ℝ, 0 < Λ → 0 < κ →
      NullMeasurableSet (o1unifBad p D E c c₁ ARev b₂ G σ β z j Λ κ) (i11Law p)

/-- **Named input (N1): measurability of the certificate events** (AUD-SPLIT2 N1; the part of
`o1meas_certEvent_nullMeasurable` used here), for every input of field 4's O1 gate and every geometry. -/
def O1UnifMeasInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ G : O1SlackGeom p.d K₀, O1UnifMeasAt p D E c c₁ ARev pRev b₂ G

/-- **Step 1 at one input and geometry: translation invariance.** The bad set at centre `z` has at most the
probability of the bad set at centre `0`. -/
def O1UnifTransAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    ∀ Λ κ : ℝ, 0 < Λ → 0 < κ →
      i11Law p (o1unifBad p D E c c₁ ARev b₂ G σ β z j Λ κ) ≤
        i11Law p (o1unifBad p D E c c₁ ARev b₂ G σ β 0 j Λ κ)

/-- **Named input, step 1: translation invariance of the bad sets** (canonical rules are translation covariant in
law; `t18wlRec` cancels the additive constant; the capped levels are translation invariant), for every input of
field 4's O1 gate and every geometry. -/
def O1UnifTransInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ G : O1SlackGeom p.d K₀, O1UnifTransAt p D E c c₁ ARev pRev b₂ G

/-- **Steps 2–3 at one input, geometry, `η`, `σ`, `β`: Lemma 13.27's sequential hypothesis along the capped
levels** (centre `0`). Every sequence of capped levels `js` has a strictly increasing subsequence `φ` and a coupling
of copies `X k` of the field (each with the pinned law `i11Law p`) such that, with outer probability `> 1 − η`, the
realization has some `Λ, κ > 0` and avoids the bad set at level `js (φ k)` for all late `k`. In the paper this is
the enhanced extraction of the recentred configurations (Prop. 13.11), the construction rerun on the limit
configuration, and Lemma 13.25 (4159–4163). -/
def O1UnifExtractAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) : Prop :=
  ∀ js : ℕ → ℤ, (∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI := mΩ
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℕ → Ω → Distribution p.d, (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧
            ENNReal.ofReal (1 - η) < P {ω | ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ ∃ K : ℕ, ∀ k ≥ K,
              X k ω ∉ o1unifBad p D E c c₁ ARev b₂ G σ β 0 (js (φ k)) Λ κ}

/-- **Named input, steps 2–3: the compactness across capped levels**, exactly where (b♭) is asked: at every
geometry where the per-realization failure is at most `η' ≥ 0` (`O1PerRealProbAt`), for every target `η > η'`. -/
def O1UnifCompactInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ (η' : ℝ) (G : O1SlackGeom p.d K₀), 0 ≤ η' → O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G →
    ∀ η : ℝ, η' < η → ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1UnifExtractAt p D E c c₁ ARev pRev b₂ η G σ β

/-! ## §3. The assembly -/

/-- **Uniformity at centre `0` from Lemma 13.27.** Measurability at centre `0` and the sequential input give one
menu entry with failure `≤ η` at every capped level. -/
theorem o1unif_origin {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) {σ : ℤ} {β : ℝ}
    (hM : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ n : ℕ, NullMeasurableSet
      (o1unifBad p D E c c₁ ARev b₂ G σ β 0 j (o1unifMenuΛ n) (o1unifMenuκ n)) (i11Law p))
    (hC : O1UnifExtractAt p D E c c₁ ARev pRev b₂ η G σ β) :
    ∃ n : ℕ, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      i11Law p (o1unifBad p D E c c₁ ARev b₂ G σ β 0 j (o1unifMenuΛ n) (o1unifMenuκ n)) ≤
        ENNReal.ofReal η := by
  have := s19_normLGFLaw_prob p
  set I := {j : ℤ // j ∈ t18pdaCapLevels p D E c ARev pRev b₂}
  set B : I → ℕ → Set (Distribution p.d) :=
    fun i n => o1unifBad p D E c c₁ ARev b₂ G σ β 0 i.1 (o1unifMenuΛ n) (o1unifMenuκ n) with hB
  have hanti : ∀ i, Antitone (B i) := fun i => o1unif_menuBad_anti p D E c c₁ ARev b₂ G σ β 0 i.1
  have hBm : ∀ i n, NullMeasurableSet (B i n) (i11Law p) := fun i n => hM i.1 i.2 n
  obtain ⟨n, hn⟩ := o1unif_finite_prefix (i11Law p) B hanti hBm η fun ι => by
    obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, hS⟩ := hC (fun k => (ι k).1) (fun k => (ι k).2)
    let _ : MeasurableSpace Ω := mΩ
    refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, lt_of_lt_of_le hS (measure_mono ?_)⟩
    rintro ω ⟨Λ, κ, -, hκ, K, hK⟩
    obtain ⟨m, hΛm, hκm⟩ := o1unif_menu_cofinal (Λ := Λ) hκ
    refine ⟨m, K, fun k hk hmem => hK k hk ?_⟩
    exact o1unif_bad_anti p D E c c₁ ARev b₂ G σ β 0 (ι (φ k)).1 hΛm (o1unifMenuκ_pos m) hκm hmem
  exact ⟨n, fun j hj => hn ⟨j, hj⟩⟩

/-- **The uniform clause at one input, geometry and target `η`, from the three inputs.** -/
theorem o1unif_at {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (hM : O1UnifMeasAt p D E c c₁ ARev pRev b₂ G)
    (hT : O1UnifTransAt p D E c c₁ ARev pRev b₂ G) {η : ℝ}
    (hC : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → O1UnifExtractAt p D E c c₁ ARev pRev b₂ η G σ β) :
    O1UniformAt p D E c c₁ ARev pRev b₂ η G := by
  intro σ hσ β hβ
  obtain ⟨n, hn⟩ := o1unif_origin G
    (fun j hj m => hM σ hσ β hβ j hj 0 _ _ (o1unifMenuΛ_pos m) (o1unifMenuκ_pos m)) (hC σ hσ β hβ)
  refine ⟨o1unifMenuΛ n, o1unifMenuκ n, o1unifMenuΛ_pos n, o1unifMenuκ_pos n, fun j hj z => ?_⟩
  exact (hT σ hσ β hβ j hj z _ _ (o1unifMenuΛ_pos n) (o1unifMenuκ_pos n)).trans (hn j hj)

/-- **O1-Unif: (b♭) `O1UniformProbInputAll`, the uniformity in level and centre from a per-realization success
probability to every smaller failure target, from the three named inputs.** -/
theorem o1unifP_holds (p : Parameters) (HM : O1UnifMeasInput p) (HT : O1UnifTransInput p)
    (HC : O1UnifCompactInput p) : O1UniformProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' G hη' hG η hη
  exact o1unif_at G (HM hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G)
    (HT hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G)
    (HC hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' G hη' hG η hη)

/-- **The frozen (b) `O1UniformInputAll`** from the same inputs (through `o1realsplit_uniform_of_prob`). -/
theorem o1unif_holds (p : Parameters) (HM : O1UnifMeasInput p) (HT : O1UnifTransInput p)
    (HC : O1UnifCompactInput p) : O1UniformInputAll p :=
  o1realsplit_uniform_of_prob p (o1unifP_holds p HM HT HC)

/-! ## §4. Variant without translation: the sequential input over levels and centres -/

/-- Lemma 13.27's sequential hypothesis along capped levels **and centres**. -/
def O1UnifExtractCentresAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) : Prop :=
  ∀ (js : ℕ → ℤ) (zs : ℕ → Space p.d), (∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI := mΩ
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℕ → Ω → Distribution p.d, (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧
            ENNReal.ofReal (1 - η) < P {ω | ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ ∃ K : ℕ, ∀ k ≥ K,
              X k ω ∉ o1unifBad p D E c c₁ ARev b₂ G σ β (zs (φ k)) (js (φ k)) Λ κ}

/-- The compactness input over levels and centres, where (b♭) is asked. -/
def O1UnifCompactCentresInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ (η' : ℝ) (G : O1SlackGeom p.d K₀), 0 ≤ η' → O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G →
    ∀ η : ℝ, η' < η → ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1UnifExtractCentresAt p D E c c₁ ARev pRev b₂ η G σ β

/-- **The uniform clause at one input, geometry and target `η`, without translation invariance.** -/
theorem o1unif_at_centres {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (hM : O1UnifMeasAt p D E c c₁ ARev pRev b₂ G) {η : ℝ}
    (hC : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1UnifExtractCentresAt p D E c c₁ ARev pRev b₂ η G σ β) :
    O1UniformAt p D E c c₁ ARev pRev b₂ η G := by
  intro σ hσ β hβ
  have := s19_normLGFLaw_prob p
  set I := {j : ℤ // j ∈ t18pdaCapLevels p D E c ARev pRev b₂} × Space p.d
  set B : I → ℕ → Set (Distribution p.d) :=
    fun i n => o1unifBad p D E c c₁ ARev b₂ G σ β i.2 i.1.1 (o1unifMenuΛ n) (o1unifMenuκ n) with hB
  have hanti : ∀ i, Antitone (B i) := fun i =>
    o1unif_menuBad_anti p D E c c₁ ARev b₂ G σ β i.2 i.1.1
  have hBm : ∀ i n, NullMeasurableSet (B i n) (i11Law p) := fun i n =>
    hM σ hσ β hβ i.1.1 i.1.2 i.2 _ _ (o1unifMenuΛ_pos n) (o1unifMenuκ_pos n)
  obtain ⟨n, hn⟩ := o1unif_finite_prefix (i11Law p) B hanti hBm η fun ι => by
    obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, hS⟩ :=
      hC σ hσ β hβ (fun k => (ι k).1.1) (fun k => (ι k).2) (fun k => (ι k).1.2)
    let _ : MeasurableSpace Ω := mΩ
    refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, lt_of_lt_of_le hS (measure_mono ?_)⟩
    rintro ω ⟨Λ, κ, -, hκ, K, hK⟩
    obtain ⟨m, hΛm, hκm⟩ := o1unif_menu_cofinal (Λ := Λ) hκ
    refine ⟨m, K, fun k hk hmem => hK k hk ?_⟩
    exact o1unif_bad_anti p D E c c₁ ARev b₂ G σ β (ι (φ k)).2 (ι (φ k)).1.1 hΛm
      (o1unifMenuκ_pos m) hκm hmem
  exact ⟨o1unifMenuΛ n, o1unifMenuκ n, o1unifMenuΛ_pos n, o1unifMenuκ_pos n,
    fun j hj z => hn (⟨j, hj⟩, z)⟩

/-- **(b♭) without translation invariance**: from measurability and the compactness input over levels and
centres. -/
theorem o1unifP_holds_centres (p : Parameters) (HM : O1UnifMeasInput p)
    (HC : O1UnifCompactCentresInput p) : O1UniformProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' G hη' hG η hη
  exact o1unif_at_centres G (HM hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ G)
    (HC hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' G hη' hG η hη)

/-! ## §5. The compactness input split as in the paper -/

/-- **Steps 2–3 split as in Lemma 13.28's proof** (and `finite_signed_profiles_uniform`): some limit space `Z`, a
convergence `Conv` of level-indexed sequences of fields to limit objects, and limit certificates `Cert Λ κ`, with
* **Lemma 13.25 (persistence)**: a limit certificate at `(Λ, κ)` makes every convergent sequence avoid the bad
  sets at `(Λ, κ)` eventually;
* **Prop. 13.11 and the construction rerun on the limit**: every sequence of capped levels has a subsequence and a
  coupling of copies of the field converging to a limit object, which is certified for some `Λ, κ > 0` with outer
  probability `> 1 − η`. -/
def O1UnifEnhancedAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) : Prop :=
  ∃ (Z : Type) (Conv : (ℕ → ℤ) → (ℕ → Distribution p.d) → Z → Prop) (Cert : ℝ → ℝ → Z → Prop),
    (∀ (js : ℕ → ℤ) (x : ℕ → Distribution p.d) (y : Z) (Λ κ : ℝ),
      (∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) → Conv js x y → Cert Λ κ y →
        ∃ K : ℕ, ∀ k ≥ K, x k ∉ o1unifBad p D E c c₁ ARev b₂ G σ β 0 (js k) Λ κ) ∧
    ∀ js : ℕ → ℤ, (∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
          letI := mΩ
          ∃ P : Measure Ω, IsProbabilityMeasure P ∧
            ∃ (X : ℕ → Ω → Distribution p.d) (Y : Ω → Z), (∀ k, Measurable (X k)) ∧
              (∀ k, P.map (X k) = i11Law p) ∧ (∀ ω, Conv (js ∘ φ) (fun k => X k ω) (Y ω)) ∧
              ENNReal.ofReal (1 - η) < P {ω | ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ Cert Λ κ (Y ω)}

/-- The split form gives the sequential input. -/
theorem o1unif_extract_of_enhanced {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} {G : O1SlackGeom p.d K₀} {σ : ℤ} {β : ℝ}
    (H : O1UnifEnhancedAt p D E c c₁ ARev pRev b₂ η G σ β) :
    O1UnifExtractAt p D E c c₁ ARev pRev b₂ η G σ β := by
  obtain ⟨Z, Conv, Cert, hpersist, hext⟩ := H
  intro js hjs
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, Y, hX, hlaw, hconv, hcert⟩ := hext js hjs
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, lt_of_lt_of_le hcert (measure_mono ?_)⟩
  rintro ω ⟨Λ, κ, hΛ, hκ, hc⟩
  exact ⟨Λ, κ, hΛ, hκ, hpersist (js ∘ φ) (fun k => X k ω) (Y ω) Λ κ (fun k => hjs (φ k)) (hconv ω) hc⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1unif_one_level
#print axioms PositiveQMetric.o1unif_finite_levels
#print axioms PositiveQMetric.o1unif_origin
#print axioms PositiveQMetric.o1unif_at
#print axioms PositiveQMetric.o1unifP_holds
#print axioms PositiveQMetric.o1unif_holds
#print axioms PositiveQMetric.o1unif_at_centres
#print axioms PositiveQMetric.o1unifP_holds_centres
#print axioms PositiveQMetric.o1unif_extract_of_enhanced
