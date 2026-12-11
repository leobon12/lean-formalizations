import PositiveQMetric.S18.O1EvMeas
import PositiveQMetric.S18.O1Ins

/-!
# O1-N47b, part 1: Lemma 13.27 on code-indexed bad sets (AUD-N F2, ruling Q74)

The paper runs Lemma 13.27 on **fixed-profile events** of a countable family (Lemma 13.26, 4157; Lemma 13.27,
4050–4089), and "makes no assertion about measurability of the existential set of all finite certificates"
(4088–4089). O1-N47 ran it on the relaxed existential set `G⁺`, which needs O1-Meas's completeness clause
(`O1MeasCodedInput`); AUD-N (F2) found that clause beyond the paper and not needed. This file runs the finite prefix
as the paper does, on code-indexed bad sets, and needs no coding input at all.

* `O1N47bCode` — a **unit code**: a template–certificate pair at unit placement, with parameters `(Λ, κ)`;
  `O1N47bCodeOK` — its metric-free admissibility at unit scale, its pinning to the unit label, and the regularity
  under which its event is measurable (deterministic; what Lemma 13.26's countable family provides).
* `o1n47bPlaced` — the code placed at the level `(σ, j)` and centre `z` (affine image, metric constants times
  `c(64^{j+σ})`); `o1n47bCodeEv` — the event that the placed code certifies the realization (`o1measFixed`).
* `o1n47b_codeEv_nullMeasurable` — **each code event is null-measurable** (O1-Meas's `o1meas_fixed_nullMeasurable`
  with O1-Ins's `o1ins_nullMeasurable`; regularity is carried by the placement, `o1n47b_reg_placed`);
  `o1n47b_codeEv_sub` — each code event lies in the certified set at the code's `(Λ, κ)`.
* `o1n47bCodeSet` — the unit configurations certified by the code; `o1n47b_codeEv_placed` — almost surely, a unit
  configuration in a code's set places to the code event (N4.1 for one fixed certificate).
* `o1n47bBad` — **the code-indexed bad set**: marks ∩ scale minus the events of the first `n + 1` codes;
  **`o1n47b_uniform`** — Lemma 13.27's sequential hypothesis on these sets gives `O1UniformAt`, at
  `Λ = 1 + Σ_{m ≤ n} |Λ_m|`, `κ = min_{m ≤ n} κ_m` ("take the minimum … over this finite prefix", 4164–4166).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Unit codes and their placement -/

/-- **A unit code**: a template–certificate pair at unit placement `(0, 1)` with unit thresholds, and the parameters
`(Λ, κ)` at which it is admissible. -/
structure O1N47bCode (d : ℕ) where
  τ : T18C7Consts × (T18O1Template d × Set (Space d))
  cert : S17.WallCertificate (Space d)
  Λ : ℝ
  κ : ℝ

/-- **A good code** (deterministic; Lemma 13.26's countable family): positive `κ`, metric-free admissibility at unit
scale (`Λ`-bounded template, slack at `2κ`, carrier margin `κ`), the certificate pinned to the unit label of its
template, and the regularity of O1-Meas (`O1MeasReg`) and O1-Ins (open `upperTube ∩ Ui`). -/
structure O1N47bCodeOK (p : Parameters) (K₀ : T18C7Consts) (c₁ : ℝ) (k : O1N47bCode p.d) : Prop where
  κ_pos : 0 < k.κ
  adm : O1MeasAdm p K₀ 1 k.Λ k.κ k.τ k.cert
  pin : O1MeasPin (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ k.τ 0 1) k.cert
  reg : O1MeasReg k.cert
  tube : IsOpen (k.cert.upperTube ∩ k.cert.Ui)

theorem o1n47b_scale_pos (j σ : ℤ) : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _

/-- **The code placed at level `(σ, j)` and centre `z`**: the affine image under `x ↦ z + v(j+σ) + 64^{j+σ} x`, metric
constants times `c(64^{j+σ})` (made positive by `o1cfgPos`; the profile is positive, `o1n47b_placed_eq`). -/
def o1n47bPlaced (p : Parameters) (c : ℝ → ℝ) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (k : O1N47bCode p.d) : S17.WallCertificate (Space p.d) :=
  k.cert.o1place (t18o1Aff (z + v (j + σ)) (o1n47b_scale_pos j σ).ne')
    (o1cfgPos (c ((64 : ℝ) ^ (j + σ)))) (o1cfgPos_pos _)

/-- **The code event** at level `(σ, j)` and centre `z`: the placed code certifies the realization
(`o1measFixed`). -/
def o1n47bCodeEv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) (k : O1N47bCode p.d) : Set (Distribution p.d) :=
  o1measFixed p D E c c₁ v σ j z k.τ (o1n47bPlaced p c v σ j z k)

/-- **The unit configurations certified by a code** (`o1cfgGood`'s body for the code's own template and
certificate): the certificate is a certificate of `O1CfgCertWith` for the configuration's metrics, and `A` has a
continuous coordinate map. -/
def o1n47bCodeSet {d : ℕ} (ξ c₁ : ℝ) (k : O1N47bCode d) : Set (O1Cfg d) :=
  {y | (∃ eX : Set (Space d × Space d),
      O1CfgCertWith y.A y.B (o1certPlaceC7S ξ (fun _ => 1) c₁ k.τ 0 1) k.cert eX) ∧
    Continuous y.A.toExtMetric.val}

/-! ## §2. Regularity and admissibility are carried by the placement -/

theorem o1n47b_measImage {d : ℕ} (φ : Space d ≃ₜ Space d) {S : Set (Space d)} (hS : MeasurableSet S) :
    MeasurableSet (φ '' S) := by
  rw [← φ.preimage_symm]
  exact φ.symm.continuous.measurable hS

theorem o1n47b_openInter {d : ℕ} (φ : Space d ≃ₜ Space d) {S T : Set (Space d)} (h : IsOpen (S ∩ T)) :
    IsOpen (φ '' S ∩ φ '' T) := by
  rw [← image_inter φ.injective]
  exact φ.isOpenMap _ h

/-- O1-Meas's regularity of a certificate is carried by an affine placement. -/
theorem o1n47b_reg_placed {d : ℕ} (cert : S17.WallCertificate (Space d)) (φ : Space d ≃ₜ Space d) {k : ℝ}
    (hk : 0 < k) (h : O1MeasReg cert) : O1MeasReg (cert.o1place φ k hk) where
  lower := ⟨fun R => (h.lower.cutK_compact R).image φ.continuous,
    fun R s => o1n47b_measImage φ (h.lower.cutJ_meas R s)⟩
  route := ⟨φ.isOpenMap _ h.route.buffer_open, o1n47b_openInter φ h.route.tube_open,
    fun R s => o1n47b_measImage φ (h.route.cutH_meas R s)⟩
  chart := ⟨fun i => o1n47b_measImage φ (h.chart.leafHole_meas i),
    fun R s => o1n47b_measImage φ (h.chart.cutHole_meas R s),
    fun R s => (h.chart.cutKc_compact R s).image φ.continuous,
    fun R s => φ.isClosedMap _ (h.chart.cutJ_closed R s),
    fun R s => (h.chart.cutH_compact R s).image φ.continuous⟩

/-- O1-Ins's regularity of a certificate is carried by an affine placement. -/
theorem o1n47b_insReg_placed {d : ℕ} (cert : S17.WallCertificate (Space d)) (φ : Space d ≃ₜ Space d) {k : ℝ}
    (hk : 0 < k) (hUi : IsOpen cert.Ui) (ht : IsOpen (cert.upperTube ∩ cert.Ui)) :
    O1InsReg (cert.o1place φ k hk) where
  Ui_open := φ.isOpenMap _ hUi
  tube_open := o1n47b_openInter φ ht

/-- **Admissibility of the placed code** at the level's scale (slack is homogeneous, the carrier margin scales). -/
theorem o1n47b_adm_placed (p : Parameters) (K₀ : T18C7Consts) (c : ℝ → ℝ) (v : ℤ → Space p.d) (σ j : ℤ)
    (z : Space p.d) {k : O1N47bCode p.d} (hadm : O1MeasAdm p K₀ 1 k.Λ k.κ k.τ k.cert) :
    O1MeasAdm p K₀ ((64 : ℝ) ^ (j + σ)) k.Λ k.κ k.τ (o1n47bPlaced p c v σ j z k) := by
  obtain ⟨hb, hs, hm⟩ := hadm
  refine ⟨hb, o1cfg_robustSlack_placed k.cert _ _ hs, ?_⟩
  have hm' : {x | ∃ y ∈ k.cert.Z, cubicalRadius (x - y) ≤ k.κ} ⊆ k.cert.Lin ∪ ⋃ i, k.cert.leafHole i := by
    simpa only [one_mul] using hm
  exact o1cfg_carrier_placed k.cert (z + v (j + σ)) (o1n47b_scale_pos j σ) (o1cfgPos_pos _) hm'

/-! ## §3. The code events: null-measurable, and inside the certified set -/

/-- **Each code event is null-measurable** (no coding input): the fixed-certificate event of the placed code, by
O1-Meas's `o1meas_fixed_nullMeasurable` and O1-Ins's `o1ins_nullMeasurable`. -/
theorem o1n47b_codeEv_nullMeasurable (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    {k : O1N47bCode p.d} (hok : O1N47bCodeOK p K₀ c₁ k) :
    NullMeasurableSet (o1n47bCodeEv p D E c c₁ v σ j z k) (i11Law p) := by
  have hadm' := o1n47b_adm_placed p K₀ c v σ j z hok.adm
  obtain ⟨harm, hEl⟩ := o1ins_arm_of_adm p K₀ (o1n47b_scale_pos j σ) c c₁ (z + v (j + σ)) hadm'
  have hUi : IsOpen k.cert.Ui := o1ins_Ui_open_of_pin p K₀ one_pos (fun _ => 1) c₁ 0 hok.adm hok.pin
  exact o1meas_fixed_nullMeasurable p D E hDpre hEpre hEB c c₁ v σ j z k.τ _
    (o1n47b_reg_placed _ _ _ hok.reg)
    (o1ins_nullMeasurable p D E hDpre hEpre hEB c c₁ v σ j z k.τ _
      (o1n47b_insReg_placed _ _ _ hUi hok.tube) harm hEl)

/-- **Soundness**: a code event lies in the certified set at the code's `(Λ, κ)`. -/
theorem o1n47b_codeEv_sub (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) {k : O1N47bCode p.d} (hok : O1N47bCodeOK p K₀ c₁ k) :
    o1n47bCodeEv p D E c c₁ v σ j z k ⊆ o1slackGood p D E c c₁ K₀ v σ j z k.Λ k.κ :=
  o1meas_fixed_sound p D E c c₁ K₀ v σ j z (o1n47b_adm_placed p K₀ c v σ j z hok.adm)

/-! ## §4. N4.1 for one code -/

/-- **N4.1 for a fixed code, at one realization**: if both rules satisfy Weyl scaling and the length property at
`h`, a unit configuration of `h` in a code's set places to the code event. -/
theorem o1n47b_codeEv_placed_at (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H c₁ : ℝ) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (k : O1N47bCode p.d) (h : Distribution p.d) (hc : 0 < c ((64 : ℝ) ^ (j + σ)))
    (hWD : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), D (addFun h f) (x, y) =
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hLD : (D h).toExtMetric.IsLength)
    (hWE : ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), E (addFun h f) (x, y) =
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hLE : (E h).toExtMetric.IsLength)
    (hy : o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h ∈ o1n47bCodeSet p.ξ.1 c₁ k) :
    h ∈ o1n47bCodeEv p D E c c₁ v σ j z k := by
  obtain ⟨⟨eX, hcw⟩, hcont⟩ := hy
  have hr := o1n47b_scale_pos j σ
  have hs : 0 < i11RawUnit p c ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h := mul_pos hc (Real.exp_pos _)
  have hA := o1cfgAt_relA p D E c ann E0 a C₀ H hr.ne' (z + v (j + σ)) h hs
  have hB := o1cfgAt_relB p D E c ann E0 a C₀ H hr.ne' (z + v (j + σ)) h hs
  have hA' := o1cfg_rec_rel p D c _ _ h hWD hLD _ hA
  have hB' := o1cfg_rec_rel p E c _ _ h hWE hLE _ hB
  have e : c ((64 : ℝ) ^ (j + σ)) = o1cfgPos (c ((64 : ℝ) ^ (j + σ))) := (o1cfgPos_of_pos hc).symm
  rw [e] at hA' hB'
  exact ⟨⟨_, o1cfg_certWith_placed D E hr (o1cfgPos_pos _) c e p.ξ.1 c₁ k.τ _ h _ _ hA' hB' hcw⟩,
    o1cfg_val_placed (t18o1Aff (z + v (j + σ)) hr.ne') (o1cfgPos_pos _) hA' hcont⟩

/-- **N4.1 for the codes**: almost surely, for every code, a unit configuration in the code's set places to the code
event (Weyl scaling and the length property of both pre-strong rules; the conull set does not depend on the code). -/
theorem o1n47b_codeEv_placed (p : Parameters) {D E : Rule p} (hD : PreStrong p D) (hE : PreStrong p E)
    (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (hc : 0 < c ((64 : ℝ) ^ (j + σ))) :
    ∀ᵐ h ∂i11Law p, ∀ k : O1N47bCode p.d,
      o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h ∈ o1n47bCodeSet p.ξ.1 c₁ k →
        h ∈ o1n47bCodeEv p D E c c₁ v σ j z k := by
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [hD.weyl (i11Law p) id hh.1.isLGFPlusCont, hD.length (i11Law p) id hh.1.isLGFPlusCont,
    hE.weyl (i11Law p) id hh.1.isLGFPlusCont, hE.length (i11Law p) id hh.1.isLGFPlusCont]
    with h hWD hLD hWE hLE
  intro k hy
  exact o1n47b_codeEv_placed_at p D E c ann E0 a C₀ H c₁ v σ j z k h hc (fun f x y => hWD f x y) hLD
    (fun f x y => hWE f x y) hLE hy

/-! ## §5. Lemma 13.27 on the code-indexed bad sets -/

/-- **The code-indexed bad set**: marks ∩ scale at the level, and none of the first `n + 1` codes certifies the
realization. -/
def o1n47bBad (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (code : ℕ → O1N47bCode p.d) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) (n : ℕ) :
    Set (Distribution p.d) :=
  o1slackEvent p D E c ARev b₂ G σ β z j ∩ ⋂ m ∈ Iic n, (o1n47bCodeEv p D E c c₁ G.v σ j z (code m))ᶜ

theorem o1n47bBad_anti (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (code : ℕ → O1N47bCode p.d) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) :
    Antitone (o1n47bBad p D E c c₁ ARev b₂ G code σ β z j) := by
  intro n n' hnn' h hh
  refine ⟨hh.1, mem_iInter₂.2 fun m hm => ?_⟩
  exact mem_iInter₂.1 hh.2 m (mem_Iic.2 ((mem_Iic.1 hm).trans hnn'))

/-- A realization certified by the `m`-th code is outside the bad sets from `n = m` on. -/
theorem o1n47bBad_not_of_code {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev b₂ : ℝ}
    {K₀ : T18C7Consts} {G : O1SlackGeom p.d K₀} {code : ℕ → O1N47bCode p.d} {σ : ℤ} {β : ℝ} {z : Space p.d}
    {j : ℤ} {m : ℕ} {h : Distribution p.d} (hm : h ∈ o1n47bCodeEv p D E c c₁ G.v σ j z (code m)) :
    h ∉ o1n47bBad p D E c c₁ ARev b₂ G code σ β z j m :=
  fun hb => mem_iInter₂.1 hb.2 m (mem_Iic.2 le_rfl) hm

/-- A realization outside marks ∩ scale is outside every bad set. -/
theorem o1n47bBad_not_of_event {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev b₂ : ℝ}
    {K₀ : T18C7Consts} {G : O1SlackGeom p.d K₀} {code : ℕ → O1N47bCode p.d} {σ : ℤ} {β : ℝ} {z : Space p.d}
    {j : ℤ} {h : Distribution p.d} (hn : h ∉ o1slackEvent p D E c ARev b₂ G σ β z j) (n : ℕ) :
    h ∉ o1n47bBad p D E c c₁ ARev b₂ G code σ β z j n :=
  fun hb => hn hb.1

/-- **The code-indexed bad sets are null-measurable** (marks ∩ scale by O1-EvMeas, `o1evmeas_nullMeasurable`;
each code event by `o1n47b_codeEv_nullMeasurable`). -/
theorem o1n47bBad_nullMeasurable (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (code : ℕ → O1N47bCode p.d)
    (hok : ∀ m, O1N47bCodeOK p K₀ c₁ (code m)) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) (n : ℕ) :
    NullMeasurableSet (o1n47bBad p D E c c₁ ARev b₂ G code σ β z j n) (i11Law p) :=
  (o1evmeas_nullMeasurable p hDpre.borel hEpre.borel c ARev b₂ G σ β z j).inter
    (NullMeasurableSet.biInter (finite_Iic n).countable fun m _ =>
      (o1n47b_codeEv_nullMeasurable p hDpre hEpre hEB c c₁ K₀ G.v σ j z (hok m)).compl)

/-- **Lemma 13.27's sequential hypothesis on the code-indexed bad sets** at `(σ, β)`, along capped levels and
centres: for every choice of levels and centres, a subsequence and copies of the field with probability
`> 1 − η` of eventually avoiding the bad set of some finite prefix of codes. -/
def O1N47bExtractAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (code : ℕ → O1N47bCode p.d) (σ : ℤ) (β : ℝ) : Prop :=
  ∀ (js : ℕ → ℤ) (zs : ℕ → Space p.d), (∀ k, js k ∈ t18pdaCapLevels p D E c ARev pRev b₂) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI := mΩ
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℕ → Ω → Distribution p.d, (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧
            ENNReal.ofReal (1 - η) < P {ω | ∃ n K : ℕ, ∀ k ≥ K,
              X k ω ∉ o1n47bBad p D E c c₁ ARev b₂ G code σ β (zs (φ k)) (js (φ k)) n}

/-- **Lemma 13.27 on code-indexed bad sets gives the uniformity** (4159–4170): with a good countable code family at
every `(σ, β)` (it may depend on `σ, β`), the sequential hypothesis gives `O1UniformAt` at
`Λ = 1 + Σ_{m ≤ n} |Λ_m|`, `κ = min_{m ≤ n} κ_m` for the prefix length `n` of Lemma 13.27. No coding input. -/
theorem o1n47b_uniform (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (code : ℤ → ℝ → ℕ → O1N47bCode p.d)
    (hok : ∀ σ β m, O1N47bCodeOK p K₀ c₁ (code σ β m))
    (hext : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β →
      O1N47bExtractAt p D E c c₁ ARev pRev b₂ η G (code σ β) σ β) :
    O1UniformAt p D E c c₁ ARev pRev b₂ η G := by
  intro σ hσ β hβ
  have := s19_normLGFLaw_prob p
  set I := {j : ℤ // j ∈ t18pdaCapLevels p D E c ARev pRev b₂} × Space p.d
  set B : I → ℕ → Set (Distribution p.d) :=
    fun i n => o1n47bBad p D E c c₁ ARev b₂ G (code σ β) σ β i.2 i.1.1 n with hB
  have hanti : ∀ i, Antitone (B i) := fun i => o1n47bBad_anti p D E c c₁ ARev b₂ G (code σ β) σ β i.2 i.1.1
  have hBm : ∀ i n, NullMeasurableSet (B i n) (i11Law p) := fun i n =>
    o1n47bBad_nullMeasurable p hDpre hEpre hEB c c₁ ARev b₂ G (code σ β) (hok σ β) σ β i.2 i.1.1 n
  obtain ⟨n, hn⟩ := o1unif_finite_prefix (i11Law p) B hanti hBm η fun ι => by
    obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, hS⟩ :=
      hext σ hσ β hβ (fun k => (ι k).1.1) (fun k => (ι k).2) (fun k => (ι k).1.2)
    exact ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hXl, hS⟩
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
  set Λ : ℝ := 1 + ∑ m ∈ Finset.range (n + 1), |(code σ β m).Λ| with hΛ
  set κ : ℝ := (Finset.range (n + 1)).inf' hne (fun m => (code σ β m).κ) with hκ
  have hΛpos : 0 < Λ := by
    have : 0 ≤ ∑ m ∈ Finset.range (n + 1), |(code σ β m).Λ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hκpos : 0 < κ := (Finset.lt_inf'_iff hne).2 fun m _ => (hok σ β m).κ_pos
  refine ⟨Λ, κ, hΛpos, hκpos, fun j hj z => le_trans (measure_mono ?_) (hn ⟨⟨j, hj⟩, z⟩)⟩
  rintro h ⟨hev, hng⟩
  refine ⟨hev, mem_iInter₂.2 fun m hm hcode => hng ?_⟩
  have hmr : m ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (mem_Iic.1 hm))
  have hΛm : (code σ β m).Λ ≤ Λ := by
    have h1 : |(code σ β m).Λ| ≤ ∑ m ∈ Finset.range (n + 1), |(code σ β m).Λ| :=
      Finset.single_le_sum (f := fun m => |(code σ β m).Λ|) (fun _ _ => abs_nonneg _) hmr
    linarith [le_abs_self (code σ β m).Λ]
  have hκm : κ ≤ (code σ β m).κ := Finset.inf'_le _ hmr
  exact o1unif_good_mono p D E c c₁ K₀ G.v σ j z hΛm hκpos hκm
    (o1n47b_codeEv_sub p D E c c₁ K₀ G.v σ j z (hok σ β m) hcode)

end PositiveQMetric

#print axioms PositiveQMetric.o1n47b_reg_placed
#print axioms PositiveQMetric.o1n47b_adm_placed
#print axioms PositiveQMetric.o1n47b_codeEv_nullMeasurable
#print axioms PositiveQMetric.o1n47b_codeEv_sub
#print axioms PositiveQMetric.o1n47b_codeEv_placed
#print axioms PositiveQMetric.o1n47bBad_nullMeasurable
#print axioms PositiveQMetric.o1n47b_uniform
