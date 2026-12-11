import PositiveQMetric.S20.B2_Composed
import PositiveQMetric.Field.AnnularCount
import PositiveQMetric.S21.WitnessTransport
import PositiveQMetric.S21.OptimalStrong
import HigherDimLQGMetric.Sphere.Scaling
import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.Interfaces.I15S21
import PositiveQMetric.S09.R7FieldOneT12
import PositiveQMetric.S08.VertexUnits
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.Interfaces.I16Geometry
import PositiveQMetric.Interfaces.I11Close

/-!
# S20-Block: the annular block inequality for local detours (`S20AnnularBlockInput`)

Target: `S20AnnularBlockInput` (`S20/B2_Inputs.lean:25`) for the canonical rule and the strong
competitor under `0 < Q p`, as SV-20.9 consumes it (`s20_ae_gridDetours`, `s20_09_ae_smallReplacements`,
`s20_ae_protected_trees`).

Paper: Lemma 13.39 (p. 89–90, text 4712–4777) and the first sentences of the proof of
Proposition 13.40 (p. 90, text 4784–4787: "Annular concentration and a grid union bound give
high-density successful local detour events at every grid center").

**Why a local event is needed.** `S20LocalDetours E D c₀ K s w r` quantifies over all finite
canonical geodesics of the *global* metric, so the event `{S20LocalDetours …}` is not determined by
the field in an annulus, and Lemma 2.3 (`annular_bad_event_count`) does not apply to it. The
marginal bound of SV-20.8 (`s20_08_local_detours`, from `S20CertifiedDetourBoundInput` and
`S20DetourScalingInput`) is about that non-local event, so it cannot feed the block inequality.
Lemma 13.39 as stated in the paper gives exactly what is needed: "arbitrarily high-probability
annulus-local events with this consequence", the determining annulus fixed once ("The outer
determining buffer never changes", text 4777). This is the one named hypothesis, stated in the
paper's normalized coordinates (`S20NormalizedLocalDetourInput`) and transported to every center
and scale here (`S20LocalDetourEventInput`). The paper's "completed measurability" is covered by
stating the inclusion almost surely: an event a.s. equal to a local event suffices.

**Proof (`s20_annularBlock_of_localEvents`).** Fix the determining annulus `(a, b)` and `p = 2`;
Lemma 2.3 (`s20blk_all_fail`, a restatement of `s20_block_all_fail`) gives a scale separation `L`. Put `L_b = L + 1`,
`A = d log 4 + 1` and the marginal failure `q = (exp(-A L_b)/2)^2`; the local input at failure
`q` gives `K`. At stage `n` and center `w` select the radii `2^{-(n + L_b i)}`, `i ≤ n / L_b`
(all in `[2^{-2n}, 2^{-n}]`, separated by `2^{-L_b}`). If every candidate radius fails, all
selected local events fail (up to a null set), and Lemma 2.3 bounds this by `2^{n'} q^{n'/2}`,
which is `≤ exp(-A n)` (`s20blk_exponent`, `n ≤ L_b n'`). So `C₀ = 1`, `q₀ = exp(-A)` and
`4^d q₀ = exp(-1) < 1`.

**Results.**
* `S20NormalizedLocalDetourInput` — the one named hypothesis: Lemma 13.39 in normalized
  coordinates (an event of the field modulo constants in a fixed annulus `ann 0 a b`, failure
  `≤ ε`, on which the local detour property holds at `(0, 1)` with cost `K`).
* `s20_localDetourInput_of_normalized` — its transport to every center and scale
  (`S20LocalDetourEventInput`, cost `K s_r(w)`), from exact covariance of both strong rules.
* `s20_annularBlock_of_localEvents` — Lemma 2.3 ⇒ the block inequality, on any probability space
  carrying a whole-space LGF.
* `s20AnnularBlockInput_holds` — **the target** for the canonical rule and the strong competitor
  (normalized LGF law, unit `s21Unit`); `s20AnnularBlockInput_holds_of_uniform` from the uniform
  local input.
* `s20AnnularBlockInput_canonical_self_false'` — **the target is FALSE as typed for the strong
  competitor `Dcomp = Ecan`** (every `c₀ ≤ 1`, every `K`, every unit), from the a.s. geodesic input
  that `s20_ae_protected_trees` itself assumes: without a strict discrepancy no mark exists
  (`s20blk_no_relevant_of_noDisc`), and the grid consequence (H1) of the target then excludes every
  geodesic piece (`s20blk_no_piece_of_gridDetours`, `s20_annularBlock_noDisc_no_pieces`).
  Unconditional form `s20AnnularBlockInput_canonical_self_false_of_Q` (canonical strong rule,
  `0 < Q`): the a.s. geodesic input comes from bounded balls (`s20blk_ae_unitSpeedGeodesic`).
* `S20NormalizedLocalDetourTemplateInput`, `s20AnnularBlockInput_holds_template` — **the corrected
  form** the consumer needs: under field 3's strict-discrepancy template premise
  (`0 < P(i15S21Template …)`, `c₀` above the template ratio).
* `s20_certifiedDetourBound_of_normalized` — the named hypothesis implies PR-SV-20-B2's
  `S20CertifiedDetourBoundInput` (it adds exactly the locality).
* `s20_localDetours_compl_le` — the marginal consequence (the form of SV-20.8's conclusion).
* `s20_ae_protected_trees_canonical` — consumer check: the result feeds `s20_ae_protected_trees`.

Scaling helpers (the event at `(w, r)` is the image of the normalized one under `x ↦ r x + w`,
the field recentred to `g(r · + w) - g_r(w)`, which has the normalized law
(`IsNormalizedLGF.map_affineComp_sub_sphereAvg`); the cost unit becomes `s_r(w)` by exact
covariance, `S13.ae_strong_similarity`):
* `s20blk_len_scale`, `s20blk_localDetours_of_scaled` — deterministic: if
  `E(r x + w, r y + w) = s E'(x, y)` and the same for `D`, the normalized local detour property of
  `(E', D')` at `(0, 1)` with cost `K` gives the property of `(E, D)` at `(w, r)` with cost `K s`
  (B2's `S20LocalDetours`; the same computation as PR-SV-20's `s20_localDetour_of_scaled` for its
  `S20LocalDetourEvent`, `S20/DetourScaling.lean`, which cannot be imported next to B2).
* `s20blk_annulus_pull`, `s20blk_rescaled_local` — locality: the preimage under
  `g ↦ g(r · + w) + c(g)` of an event of the field modulo constants in `ann 0 a b` is an event of
  the field modulo constants in `ann w (a r) (b r)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)
open HigherDimLFPP (Rd)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

variable {d : ℕ}

/-! ### Scaling helpers (Lemma 13.39 is proved in normalized coordinates) -/

/-- Curve length scales with a constant dilation of the metric. -/
theorem s20blk_len_scale {E E' : ExtMetric (Space d)} {s : ℝ≥0∞} {J J' : ℝ → Space d}
    (a b : ℝ) (h : ∀ t t', E (J t, J t') = s * E' (J' t, J' t')) :
    E.len J a b = s * E'.len J' a b := by
  show eVariationOn (E.pt ∘ J) (Icc a b) = s * eVariationOn (E'.pt ∘ J') (Icc a b)
  unfold eVariationOn
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, ExtMetric.edist_pt]
  exact h _ _

/-- **Scaling of B2's local detour property.** If both metrics are the normalized ones dilated by
the same factor `s > 0` under `x ↦ r x + w`, the normalized property at `(0, 1)` with cost `K`
gives the property at `(w, r)` with cost `K s`. -/
theorem s20blk_localDetours_of_scaled {E D E' D' : ExtMetric (Space d)} {c₀ K r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) {w : Space d}
    (hE : ∀ x y, E (r • x + w, r • y + w) = ENNReal.ofReal s * E' (x, y))
    (hD : ∀ x y, D (r • x + w, r • y + w) = ENNReal.ofReal s * D' (x, y))
    (h1 : S20LocalDetours E' D' c₀ K 1 0 1) :
    S20LocalDetours E D c₀ K s w r := by
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hst : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  set φ : Space d → Space d := fun y => r⁻¹ • (y - w) with hφ
  set ψ : Space d → Space d := fun x => r • x + w with hψ
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by
    simp only [hψ, hφ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hφψ : ∀ x, φ (ψ x) = x := fun x => by
    simp only [hψ, hφ, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hEφ : ∀ y y', E (y, y') = ENNReal.ofReal s * E' (φ y, φ y') := fun y y' => by
    have := hE (φ y) (φ y')
    rwa [show r • φ y + w = y from hψφ y, show r • φ y' + w = y' from hψφ y'] at this
  have hDφ : ∀ y y', D (y, y') = ENNReal.ofReal s * D' (φ y, φ y') := fun y y' => by
    have := hD (φ y) (φ y')
    rwa [show r • φ y + w = y from hψφ y, show r • φ y' + w = y' from hψφ y'] at this
  have hbox : ∀ (y : Space d) (θ : ℝ), y ∈ obox w (θ * r) ↔ φ y ∈ obox 0 θ := by
    intro y θ
    simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, hφ]
    refine forall_congr' fun i => ?_
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
    rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_comm r θ]
  have hbox1 : ∀ y : Space d, y ∈ obox w r ↔ φ y ∈ obox 0 1 := fun y => by
    rw [← hbox y 1, one_mul]
  have hbox4 : ∀ y : Space d, y ∈ obox w (4 * r) ↔ φ y ∈ obox 0 (4 * 1) := fun y => by
    rw [mul_one, ← hbox y 4]
  have hφlip : ∀ (f : ℝ → Space d) (S : Set ℝ), ContinuousOn (E.pt ∘ f) S →
      ContinuousOn (E'.pt ∘ (φ ∘ f)) S := by
    intro f S hf
    have hL : LipschitzWith (ENNReal.ofReal s)⁻¹.toNNReal
        (fun y : E.Space => E'.pt (φ (E.val y))) := fun y y' => by
      simp only [ExtMetric.edist_pt]
      rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hs0)]
      have h := hEφ (E.val y) (E.val y')
      change E' (φ (E.val y), φ (E.val y')) ≤ (ENNReal.ofReal s)⁻¹ * E (E.val y, E.val y')
      rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
    exact hL.continuous.comp_continuousOn hf
  have hψlip : ∀ (f : ℝ → Space d) (S : Set ℝ), ContinuousOn (E'.pt ∘ f) S →
      ContinuousOn (E.pt ∘ (ψ ∘ f)) S := by
    intro f S hf
    have hL : LipschitzWith (ENNReal.ofReal s).toNNReal
        (fun y : E'.Space => E.pt (ψ (E'.val y))) := fun y y' => by
      simp only [ExtMetric.edist_pt]
      rw [ENNReal.coe_toNNReal hst]
      exact (hE (E'.val y) (E'.val y')).le
    exact hL.continuous.comp_continuousOn hf
  have hcont_aff : Continuous φ := (continuous_id.sub continuous_const).const_smul r⁻¹
  have hcont_ψ : Continuous ψ := (continuous_id.const_smul r).add continuous_const
  rintro J c e ⟨hce, hJc, hJcont, hinj, hfin, hgeo⟩ t ht hin hcout heout
  set J' : ℝ → Space d := φ ∘ J with hJ'
  have hJJ : ∀ τ, J τ = ψ (J' τ) := fun τ => (hψφ (J τ)).symm
  have hlenJ : ∀ a b, E.len J a b = ENNReal.ofReal s * E'.len J' a b :=
    fun a b => s20blk_len_scale a b fun τ τ' => hEφ (J τ) (J τ')
  have hJ'c : E'.IsCurve J' c e := ⟨hJc.1, hφlip J _ hJc.2⟩
  have hJ'cont : ContinuousOn J' (Icc c e) := hcont_aff.comp_continuousOn hJcont
  have hJ'inj : InjOn J' (Icc c e) := fun x hx y hy hxy => by
    apply hinj hx hy
    rw [hJJ x, hJJ y]
    simp only [hJ', Function.comp_apply] at hxy ⊢
    rw [hxy]
  have hJ'fin : E'.len J' c e ≠ ⊤ := by
    intro htop
    apply hfin
    rw [hlenJ, htop, ENNReal.mul_top hs0]
  have hJ'geo : ∀ a b, c ≤ a → a ≤ b → b ≤ e → E'.len J' a b = E' (J' a, J' b) := by
    intro a b ha hab hb
    have h := hgeo a b ha hab hb
    rw [hlenJ, hEφ] at h
    exact (ENNReal.mul_right_inj hs0 hst).mp h
  obtain ⟨R', sm, sp, u, v, a, hcsm, hsm, hsp, hspe, hR'c, hR'cont, hR'inj, hR'0, hR'1, havoid,
      hR'box, hR'len, hu, huv, hv, ha, hmid, hmark⟩ :=
    h1 J' c e ⟨hce, hJ'c, hJ'cont, hJ'inj, hJ'fin, hJ'geo⟩ t ht ((hbox1 _).mp hin)
      (fun h => hcout ((hbox4 _).mpr h)) (fun h => heout ((hbox4 _).mpr h))
  set R : ℝ → Space d := ψ ∘ R' with hR
  have hRR : ∀ σ, R' σ = φ (R σ) := fun σ => (hφψ (R' σ)).symm
  have hlenR : ∀ a b, E.len R a b = ENNReal.ofReal s * E'.len R' a b :=
    fun a b => s20blk_len_scale a b fun σ σ' => by rw [hRR σ, hRR σ']; exact hEφ (R σ) (R σ')
  refine ⟨R, sm, sp, u, v, s * a, hcsm, hsm, hsp, hspe, ⟨hR'c.1, hψlip R' _ hR'c.2⟩,
    hcont_ψ.comp_continuousOn hR'cont, ?_, ?_, ?_, ?_, ?_, ?_, hu, huv, hv, mul_pos hs ha, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hR'inj hx hy
    rw [hRR x, hRR y]
    simp only [hR, Function.comp_apply] at hxy ⊢
    rw [hxy]
  · simp only [hR, Function.comp_apply, hR'0, hJ']
    exact hψφ (J sm)
  · simp only [hR, Function.comp_apply, hR'1, hJ']
    exact hψφ (J sp)
  · intro σ hσ hmem
    obtain ⟨τ, hτ, hτeq⟩ := hmem
    exact havoid σ hσ ⟨τ, hτ, by rw [hRR σ, ← hτeq]; rfl⟩
  · intro σ hσ
    have := hR'box hσ
    rw [hRR σ] at this
    exact (hbox4 _).mpr this
  · rw [hlenR]
    calc ENNReal.ofReal s * E'.len R' 0 1 ≤ ENNReal.ofReal s * ENNReal.ofReal (K * 1) :=
          mul_le_mul_right hR'len _
      _ = ENNReal.ofReal (K * s) := by
          rw [← ENNReal.ofReal_mul hs.le]
          congr 1
          ring
  · rw [hlenR]
    calc ENNReal.ofReal s * E'.len R' u v < ENNReal.ofReal s * ENNReal.ofReal (c₀ * a) :=
          ENNReal.mul_lt_mul_right hs0 hst hmid
      _ = ENNReal.ofReal (c₀ * (s * a)) := by
          rw [← ENNReal.ofReal_mul hs.le]
          congr 1
          ring
  · rw [hDφ, ← hRR u, ← hRR v, ENNReal.ofReal_mul hs.le]
    exact ENNReal.mul_lt_mul_right hs0 hst hmark

/-- The pulled-back test function of a function supported in `ann 0 a b` is supported in
`ann w (a r) (b r)`. -/
theorem s20blk_annulus_pull {r : ℝ} (hr : 0 < r) (w : Rd d) {a b : ℝ} (φ : TestRd0 d)
    (hs : tsupport (φ.1 : Rd d → ℝ) ⊆ ann 0 a b) :
    tsupport ((testAffinePull0 r w φ).1 : Rd d → ℝ) ⊆ ann w (a * r) (b * r) := by
  rw [testAffinePull0_val, tsupport_testAffinePull hr.ne']
  rintro x ⟨y, hy, rfl⟩
  have h := hs hy
  change a < ‖y - 0‖ ∧ ‖y - 0‖ < b at h
  rw [sub_zero] at h
  change a * r < ‖affinePt r w y - w‖ ∧ ‖affinePt r w y - w‖ < b * r
  have heq : ‖affinePt r w y - w‖ = r * ‖y‖ := by
    rw [affinePt_apply, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [heq]
  constructor <;> nlinarith [h.1, h.2]

/-- **Locality of the rescaled field.** For any additive constant `f g`, the preimage under
`g ↦ h(r · + w) + f g` of an event of the field modulo constants in `ann 0 a b` is an event of the
field modulo constants in `ann w (a r) (b r)`. (Mean-zero pairings do not see the constant.) -/
theorem s20blk_rescaled_local {r : ℝ} (hr : 0 < r) (w : Rd d) {a b : ℝ} (f : DistRd d → ℝ)
    {G : Set (DistRd d)}
    (hG : MeasurableSet[restrictionSigma (id : DistRd d → DistRd d) (ann 0 a b)] G) :
    MeasurableSet[restrictionSigma (id : DistRd d → DistRd d) (ann w (a * r) (b * r))]
      ((fun g => addConst (affineComp r w g) (f g)) ⁻¹' G) := by
  obtain ⟨S, hS, rfl⟩ := hG
  have hsrc : Measurable[restrictionSigma (id : DistRd d → DistRd d) (ann w (a * r) (b * r))]
      (fun g (ψ : {ψ : TestRd0 d // tsupport (ψ.1 : Rd d → ℝ) ⊆ ann w (a * r) (b * r)}) =>
        id g ψ.1.1) := Measurable.of_comap_le le_rfl
  have hm : Measurable[restrictionSigma (id : DistRd d → DistRd d) (ann w (a * r) (b * r))]
      (fun g (φ : {φ : TestRd0 d // tsupport (φ.1 : Rd d → ℝ) ⊆ ann 0 a b}) =>
        id (addConst (affineComp r w g) (f g)) φ.1.1) := by
    refine (@measurable_pi_iff _ _ _
      (restrictionSigma (id : DistRd d → DistRd d) (ann w (a * r) (b * r))) _ _).2 fun φ => ?_
    let ψ : {ψ : TestRd0 d // tsupport (ψ.1 : Rd d → ℝ) ⊆ ann w (a * r) (b * r)} :=
      ⟨testAffinePull0 r w φ.1, s20blk_annulus_pull hr w φ.1 φ.2⟩
    have heq : (fun g => id (addConst (affineComp r w g) (f g)) φ.1.1) =
        fun g : DistRd d => (r ^ d)⁻¹ * (id g : DistRd d) ψ.1.1 := by
      funext g
      simp only [id]
      rw [addConst_apply_testRd0, affineComp_apply]
      rfl
    rw [heq]
    exact ((measurable_pi_apply ψ).comp hsrc).const_mul _
  exact hm hS


/-- **Lemma 13.39 (SV-20.8), annulus-local form** — the named hypothesis of S20-Block.

There is a fixed determining annulus `a < ‖x - w‖ < b` (in units of the scale `r`) such that for
every failure probability `ε > 0` there is a deterministic cost constant `K ≥ 0` and, at every
center `w` and scale `r > 0`, an event `G` determined by the field in the annulus
`ann w (a r) (b r)` (modulo additive constants: `restrictionSigma`), of failure probability
`≤ ε`, on which (almost surely) the local detour property holds with cost `K s_r(w)`.
Paper: text 4712–4717 ("arbitrarily high-probability annulus-local events with this consequence
… The constants and determining annulus are fixed before the geodesic is chosen") and 4777
("The outer determining buffer never changes"). -/
def S20LocalDetourEventInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Distribution d) (E D : Ω → ExtMetric (Space d)) (c₀ : ℝ)
    (sc : Ω → ℝ → Space d → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (w : Space d) (r : ℝ), 0 < r → ∃ G : Set Ω,
      MeasurableSet[restrictionSigma h (ann w (a * r) (b * r))] G ∧ P.real Gᶜ ≤ ε ∧
      ∀ᵐ ω ∂P, ω ∈ G → S20LocalDetours (E ω) (D ω) c₀ K (sc ω r w) w r

/-- Lemma 2.3 at one center with all selected events failing: a restatement of
`s20_block_all_fail` (`S20/BlockFailure.lean:40`, same proof), which cannot be imported next to
the B2 files (`S20/GridLattice` and `S20/B2_09Deterministic` both define `s20Grid`). -/
theorem s20blk_all_fail (hd : 1 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) :
    ∃ L : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (w : Rd d) (r : ℕ → ℝ), (∀ i, 0 < r i) → (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) →
      ∀ (n : ℕ) (U : Fin n → Set (Rd d)) (F : Fin n → Set Ω),
      (∀ i, U i ⊆ ann w (a * r i) (b * r i)) →
      (∀ i, MeasurableSet[restrictionSigma h (U i)] (F i)) →
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (∀ i, P.real (F i) ≤ q) →
      P {ω | ∀ i, ω ∈ F i} ≤ ENNReal.ofReal ((2 : ℝ) ^ n * q ^ ((n : ℝ) / p)) := by
  classical
  obtain ⟨κ, hκ, L, hL⟩ := annular_bad_event_count hd ha hab hp
  refine ⟨L, ?_⟩
  intro Ω _ P _ h hh w r hr hstep n U F hU hF q hq hq1 hFq
  have hbound := hL P h hh w (fun _ => w) r hr hstep
    (fun i => by simp only [sub_self, norm_zero]; exact (mul_pos hκ (hr i)).le)
    n U F hU hF q 1 hq hq1 zero_le_one hFq
  refine (measure_mono ?_).trans (by simpa only [one_mul] using hbound)
  intro ω hω
  simp only [mem_ofPred_eq]
  have : (Finset.univ : Finset (Fin n)).filter (fun i => ω ∈ F i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hω i
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- The exponent: a restatement of `s20_block_exponent` (`S20/BlockFailure.lean:92`, same
proof). With `q ≤ (exp(-A L_b)/2)^p` and `n ≤ L_b n'`, `2^n' q^(n'/p) ≤ exp(-A n)`. -/
theorem s20blk_exponent {A p q Lb : ℝ} {n n' : ℕ} (hA : 0 ≤ A) (hp : 0 < p) (hq : 0 ≤ q)
    (hqA : q ≤ (Real.exp (-A * Lb) / 2) ^ p) (hn : (n : ℝ) ≤ Lb * n') :
    (2 : ℝ) ^ n' * q ^ ((n' : ℝ) / p) ≤ Real.exp (-A * n) := by
  have he : 0 ≤ Real.exp (-A * Lb) / 2 := by positivity
  have h1 : q ^ (1 / p) ≤ Real.exp (-A * Lb) / 2 := by
    calc q ^ (1 / p) ≤ ((Real.exp (-A * Lb) / 2) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hq hqA (by positivity)
      _ = Real.exp (-A * Lb) / 2 := by
          rw [← Real.rpow_mul he, mul_one_div_cancel hp.ne', Real.rpow_one]
  have h2 : q ^ ((n' : ℝ) / p) = (q ^ (1 / p)) ^ n' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    congr 1
    ring
  have h3 : (2 : ℝ) ^ n' * (q ^ (1 / p)) ^ n' ≤ (Real.exp (-A * Lb)) ^ n' := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n'
  rw [h2]
  refine h3.trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- `4^d exp(-(d log 4 + 1)) = exp(-1) < 1`. -/
theorem s20blk_rate_lt_one (d : ℕ) :
    (4 : ℝ) ^ d * Real.exp (-((d : ℝ) * Real.log 4 + 1)) < 1 := by
  have h4 : (4 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h4, ← Real.exp_add]
  apply Real.exp_lt_one_iff.mpr
  linarith

/-- The selected radii lie in the candidate range: `n ≤ n + L_b i ≤ 2 n` for `i ≤ n / L_b`. -/
theorem s20blk_idx_le {n Lb i : ℕ} (hi : i < n / Lb + 1) : n + Lb * i ≤ 2 * n := by
  have h1 : i ≤ n / Lb := Nat.lt_succ_iff.mp hi
  have h2 : Lb * i ≤ Lb * (n / Lb) := Nat.mul_le_mul_left Lb h1
  have h3 : Lb * (n / Lb) ≤ n := Nat.mul_div_le n Lb
  omega

/-- `n ≤ L_b (n / L_b + 1)` as reals. -/
theorem s20blk_n_le {n Lb : ℕ} (hLb : 0 < Lb) : (n : ℝ) ≤ (Lb : ℝ) * ((n / Lb + 1 : ℕ) : ℝ) := by
  have := Nat.lt_mul_div_succ n hLb
  exact_mod_cast this.le

/-- **S20-Block, generic form.** On any probability space carrying a whole-space LGF `h`, the
annulus-local form of Lemma 13.39 and Lemma 2.3 give the annular block inequality for local
detours for some deterministic cost constant `K ≥ 0`. -/
theorem s20_annularBlock_of_localEvents (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsWholeSpaceLGF h P)
    {E D : Ω → ExtMetric (Space d)} {c₀ : ℝ} {sc : Ω → ℝ → Space d → ℝ}
    (hloc : S20LocalDetourEventInput P h E D c₀ sc) :
    ∃ K : ℝ, 0 ≤ K ∧ S20AnnularBlockInput P E D c₀ K sc := by
  obtain ⟨a, b, ha, hab, hloc⟩ := hloc
  obtain ⟨L, hL⟩ := s20blk_all_fail (p := 2) hd ha hab one_lt_two
  set Lb : ℕ := L + 1 with hLbdef
  have hLb : 0 < Lb := Nat.succ_pos L
  set A : ℝ := (d : ℝ) * Real.log 4 + 1 with hAdef
  have hA : 0 ≤ A := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  set q : ℝ := (Real.exp (-A * Lb) / 2) ^ (2 : ℝ) with hqdef
  have hbase0 : 0 ≤ Real.exp (-A * Lb) / 2 := by positivity
  have hbase1 : Real.exp (-A * Lb) / 2 ≤ 1 := by
    have : Real.exp (-A * Lb) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ A * (Lb : ℝ) := mul_nonneg hA (Nat.cast_nonneg _)
      linarith)
    linarith
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hq1 : q ≤ 1 := Real.rpow_le_one hbase0 hbase1 (by norm_num)
  obtain ⟨K, hK, hG⟩ := hloc q hq0
  refine ⟨K, hK, 1, Real.exp (-A), zero_le_one, (Real.exp_pos _).le, ?_, ?_⟩
  · simpa only [hAdef] using s20blk_rate_lt_one d
  intro n w
  set n' : ℕ := n / Lb + 1 with hn'def
  set rr : ℕ → ℝ := fun i => s20rad (n + Lb * i) with hrrdef
  have hrr : ∀ i, 0 < rr i := fun i => by simp only [hrrdef, s20rad]; positivity
  have hstep : ∀ i, rr (i + 1) ≤ (1 / 2 : ℝ) ^ L * rr i := by
    intro i
    simp only [hrrdef, s20rad]
    rw [show n + Lb * (i + 1) = (n + Lb * i) + 1 + L by rw [hLbdef]; ring, pow_add, pow_succ]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (n + Lb * i) := by positivity
    have h1 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
    nlinarith
  choose G hGm hGP hGae using fun i : ℕ => hG w (rr i) (hrr i)
  have hblock := hL P h hh w rr hrr hstep n' (fun i => ann w (a * rr i) (b * rr i))
    (fun i => (G i)ᶜ) (fun _ => subset_rfl) (fun i => (hGm i).compl) q hq0.le hq1
    (fun i => hGP i)
  have hsub : {ω | ∀ m, n ≤ m → m ≤ 2 * n →
      ¬ S20LocalDetours (E ω) (D ω) c₀ K (sc ω (s20rad m) w) w (s20rad m)} ≤ᵐ[P]
      {ω | ∀ i : Fin n', ω ∈ (G i)ᶜ} := by
    filter_upwards [ae_all_iff.mpr hGae] with ω hω hfail
    intro i hi
    exact hfail (n + Lb * i) (Nat.le_add_right n _) (s20blk_idx_le i.2) (hω i hi)
  have hexp : (2 : ℝ) ^ n' * q ^ ((n' : ℝ) / 2) ≤ Real.exp (-A * n) :=
    s20blk_exponent hA two_pos hq0.le le_rfl (s20blk_n_le hLb)
  calc P {ω | ∀ m, n ≤ m → m ≤ 2 * n →
        ¬ S20LocalDetours (E ω) (D ω) c₀ K (sc ω (s20rad m) w) w (s20rad m)}
      ≤ P {ω | ∀ i : Fin n', ω ∈ (G i)ᶜ} := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n' * q ^ ((n' : ℝ) / 2)) := hblock
    _ ≤ ENNReal.ofReal (1 * Real.exp (-A) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [one_mul, ← Real.exp_nat_mul]
        refine hexp.trans (le_of_eq ?_)
        ring_nf

/-- The marginal consequence of the local input (the form of SV-20.8's conclusion): with the
cost constant of failure level `ε`, the local detour property fails with probability `≤ ε` at
every center and scale. -/
theorem s20_localDetours_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Distribution d} {E D : Ω → ExtMetric (Space d)} {c₀ : ℝ}
    {sc : Ω → ℝ → Space d → ℝ} [IsFiniteMeasure P]
    (hloc : S20LocalDetourEventInput P h E D c₀ sc) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : Space d) (r : ℝ), 0 < r →
      P {ω | ¬ S20LocalDetours (E ω) (D ω) c₀ K (sc ω r w) w r} ≤ ENNReal.ofReal ε := by
  obtain ⟨a, b, -, -, hloc⟩ := hloc
  obtain ⟨K, hK, hG⟩ := hloc ε hε
  refine ⟨K, hK, fun w r hr => ?_⟩
  obtain ⟨G, -, hGP, hGae⟩ := hG w r hr
  have hsub : {ω | ¬ S20LocalDetours (E ω) (D ω) c₀ K (sc ω r w) w r} ≤ᵐ[P] Gᶜ := by
    filter_upwards [hGae] with ω hω hfail hωG
    exact hfail (hω hωG)
  refine (measure_mono_ae hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P Gᶜ)]
  exact ENNReal.ofReal_le_ofReal hGP

/-- The target from the uniform (every center and scale) local input: for the canonical rule
`Ecan` and the strong competitor `Dcomp` on the normalized LGF law with the actual local unit
`s_r(z) = s21Unit p r z`. -/
theorem s20AnnularBlockInput_holds_of_uniform (p : Parameters) (Ecan Dcomp : Rule p)
    (_hE : Strong p Ecan) (_hD : Strong p Dcomp) (_hQ : 0 < Q p) {c₀ : ℝ}
    (hloc : S20LocalDetourEventInput (normLGFLaw p.d) id
      (fun g => (Ecan g).toExtMetric) (fun g => (Dcomp g).toExtMetric) c₀
      (fun g r z => s21Unit p r z g)) :
    ∃ K : ℝ, 0 ≤ K ∧ S20AnnularBlockInput (normLGFLaw p.d)
      (fun g => (Ecan g).toExtMetric) (fun g => (Dcomp g).toExtMetric) c₀ K
      (fun g r z => s21Unit p r z g) := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  exact s20_annularBlock_of_localEvents hd1 (normLGFLaw p.d) id hnorm.1 hloc

/-- **Lemma 13.39 in normalized coordinates** — the named hypothesis of S20-Block (canonical rule
`Ecan`, competitor `Dcomp`). There is a fixed determining annulus `ann 0 a b` such that for every
failure probability `ε > 0` there are a deterministic cost `K ≥ 0` and an event `G` of the
normalized field modulo constants in `ann 0 a b`, of failure probability `≤ ε` under the
normalized law, on which (almost surely) every finite canonical geodesic through the inner test
cube `obox 0 1` with endpoints outside `obox 0 4` has a protected marked replacement in `obox 0 4`
of cost `≤ K` (the unit `s_1(0) = 1` of the normalized field).
Paper: Lemma 13.39 (text 4712–4777): "Work in normalized coordinates. Let Ω = {1 < |x|∞ < 4} and
enlarge its field buffer slightly, including the Euclidean unit averaging sphere", "The outer
determining buffer never changes. This proves the required uniform local event." The Euclidean
annulus `ann 0 a b` with `a < 1 < √d·4 < b` contains that buffer. -/
def S20NormalizedLocalDetourInput (p : Parameters) (Ecan Dcomp : Rule p) (c₀ : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∃ G : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) (ann 0 a b)] G ∧
    (normLGFLaw p.d).real Gᶜ ≤ ε ∧
    ∀ᵐ g ∂(normLGFLaw p.d), g ∈ G →
      S20LocalDetours (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ K 1 0 1

/-- **Scaling step of Lemma 13.39.** The normalized local event moves to every center `w` and
scale `r > 0`: its preimage under the recentred rescaling `g ↦ g(r · + w) - g_r(w)` is determined
by the field modulo constants in `ann w (a r) (b r)` (`s20blk_rescaled_local`), has the same
probability (the recentred field has the normalized law), and on it the local detour property
holds with cost `K s_r(w)` (exact covariance of both strong rules, `S13.ae_strong_similarity`, and
the deterministic transfer `s20blk_localDetours_of_scaled`). -/
theorem s20_localDetourInput_of_normalized (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {c₀ : ℝ}
    (hN : S20NormalizedLocalDetourInput p Ecan Dcomp c₀) :
    S20LocalDetourEventInput (normLGFLaw p.d) id (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) c₀ (fun g r z => s21Unit p r z g) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := normLGFLaw p.d with hμ
  obtain ⟨a, b, ha, hab, hN⟩ := hN
  refine ⟨a, b, ha, hab, fun ε hε => ?_⟩
  obtain ⟨K, hK, G, hGm, hGP, hGae⟩ := hN ε hε
  refine ⟨K, hK, fun w r hr => ?_⟩
  set T : Distribution p.d → Distribution p.d :=
    fun g => addConst (affineComp r w g) (-sphereAvg g r w) with hTdef
  have hT : Measurable T := (measurable_id.affineComp r w).addConst
    ((measurable_sphereAvg_left r w).comp measurable_id).neg
  have hmap : μ.map T = μ := by
    have := hnorm.map_affineComp_sub_sphereAvg hd2 hr w
    simpa [Measure.map_id] using this
  refine ⟨T ⁻¹' G, s20blk_rescaled_local hr w (fun g => -sphereAvg g r w) hGm, ?_, ?_⟩
  · have hGc : MeasurableSet Gᶜ := (restrictionSigma_le_ambient measurable_id _ _ hGm).compl
    rw [← preimage_compl, measureReal_def, ← Measure.map_apply hT hGc, hmap]
    exact hGP
  · have hsimE := S13.ae_strong_similarity p Ecan hE.2.1 (Q p) μ id hnorm ⟨r, hr⟩ w
      (hE.2.2 μ id hplus ⟨r, hr⟩ w)
    have hsimD := S13.ae_strong_similarity p Dcomp hD.2.1 (Q p) μ id hnorm ⟨r, hr⟩ w
      (hD.2.2 μ id hplus ⟨r, hr⟩ w)
    have hpull : ∀ᵐ g ∂μ, T g ∈ G → S20LocalDetours (Ecan (T g)).toExtMetric
        (Dcomp (T g)).toExtMetric c₀ K 1 0 1 := by
      have h0 : ∀ᵐ g' ∂(μ.map T), g' ∈ G → S20LocalDetours (Ecan g').toExtMetric
          (Dcomp g').toExtMetric c₀ K 1 0 1 := by rw [hmap]; exact hGae
      exact ae_of_ae_map hT.aemeasurable h0
    filter_upwards [hsimE, hsimD, hpull] with g hEg hDg hg hgG
    have hs : 0 < s21Unit p r w g := by
      unfold s21Unit
      exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hr.ne') _) (Real.exp_pos _)
    have hunit : s21Unit p r w g = r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg g r w) := by
      rw [s21Unit, abs_of_pos hr]
    refine s20blk_localDetours_of_scaled hr hs ?_ ?_ (hg hgG)
    · intro x y
      have := hEg x y
      rw [add_comm w, add_comm w] at this
      rw [hunit]
      exact this
    · intro x y
      have := hDg x y
      rw [add_comm w, add_comm w] at this
      rw [hunit]
      exact this

/-- **Consistency with B2's inputs.** The normalized local input implies PR-SV-20-B2's
`S20CertifiedDetourBoundInput` (SV-20.3–.7 at `(0, 1)`, with the constant bound `F = K`); so the
named hypothesis of S20-Block strengthens that input exactly by the locality of the event. -/
theorem s20_certifiedDetourBound_of_normalized (p : Parameters) (Ecan Dcomp : Rule p) {c₀ : ℝ}
    (hN : S20NormalizedLocalDetourInput p Ecan Dcomp c₀) :
    S20CertifiedDetourBoundInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) c₀ := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  intro ε hε
  obtain ⟨a, b, -, -, hN⟩ := hN
  set ε' : ℝ := min ε 1 / 2 with hε'def
  have hε'0 : 0 < ε' := half_pos (lt_min hε one_pos)
  have hε'1 : ε' < ε := by
    have := min_le_left ε 1
    rw [hε'def]; linarith
  have hε'2 : ε' < 1 := by
    have := min_le_right ε 1
    rw [hε'def]; linarith
  obtain ⟨K, -, G, hGm, hGP, hGae⟩ := hN ε' hε'0
  set μ := normLGFLaw p.d
  set B : Set (Distribution p.d) := {g | ¬ (g ∈ G → S20LocalDetours (Ecan g).toExtMetric
    (Dcomp g).toExtMetric c₀ K 1 0 1)}
  have hB : μ B = 0 := ae_iff.mp hGae
  have hGmeas : MeasurableSet G := restrictionSigma_le_ambient measurable_id _ _ hGm
  refine ⟨G \ toMeasurable μ B, fun _ => K, ?_, fun g hg => ?_⟩
  · have hB' : μ (toMeasurable μ B) = 0 := by rw [measure_toMeasurable]; exact hB
    have h1 : μ (G \ toMeasurable μ B) = μ G := measure_sdiff_null hB'
    have h2 : μ G = 1 - μ Gᶜ := by
      have := prob_compl_eq_one_sub (μ := μ) hGmeas.compl
      rwa [compl_compl] at this
    have h3 : μ Gᶜ ≤ ENNReal.ofReal ε' := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Gᶜ)]
      exact ENNReal.ofReal_le_ofReal hGP
    rw [h1, h2]
    calc ENNReal.ofReal (1 - ε) < ENNReal.ofReal (1 - ε') :=
          (ENNReal.ofReal_lt_ofReal_iff' ).mpr ⟨by linarith, by linarith⟩
      _ = 1 - ENNReal.ofReal ε' := by
          rw [ENNReal.ofReal_sub _ hε'0.le, ENNReal.ofReal_one]
      _ ≤ 1 - μ Gᶜ := tsub_le_tsub_left h3 1
  · have hgG : g ∈ G := hg.1
    have hgB : g ∉ B := fun h => hg.2 (subset_toMeasurable μ B h)
    simp only [B, mem_ofPred_eq, not_not] at hgB
    exact hgB hgG

/-- **S20-Block (target).** For the canonical rule `Ecan` and the strong competitor `Dcomp`
under `0 < Q p`, on the normalized LGF law with the actual local unit `s_r(z) = s21Unit p r z`:
from Lemma 13.39 in normalized coordinates (`S20NormalizedLocalDetourInput`, the one named
hypothesis), there is a deterministic `K ≥ 0` with `S20AnnularBlockInput` — exactly the input of
`s20_ae_gridDetours`, `s20_09_ae_smallReplacements` and `s20_ae_protected_trees`. -/
theorem s20AnnularBlockInput_holds (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) (hQ : 0 < Q p) {c₀ : ℝ}
    (hN : S20NormalizedLocalDetourInput p Ecan Dcomp c₀) :
    ∃ K : ℝ, 0 ≤ K ∧ S20AnnularBlockInput (normLGFLaw p.d)
      (fun g => (Ecan g).toExtMetric) (fun g => (Dcomp g).toExtMetric) c₀ K
      (fun g r z => s21Unit p r z g) :=
  s20AnnularBlockInput_holds_of_uniform p Ecan Dcomp hE hD hQ
    (s20_localDetourInput_of_normalized p Ecan Dcomp hE hD hN)

/-- **Consumer check.** The target feeds Proposition 13.40's almost-sure assembly
`s20_ae_protected_trees` for the canonical rule and the strong competitor, with the remaining
SV-20.9 inputs and the a.s. sample inputs unchanged. -/
theorem s20_ae_protected_trees_canonical (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) (hQ : 0 < Q p) {c₀ : ℝ}
    (hN : S20NormalizedLocalDetourInput p Ecan Dcomp c₀)
    (hmom : S20InverseCrossingMomentInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g r z => s21Unit p r z g))
    (hocc : S20GeodesicOccupationInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric))
    (hsample : ∀ᵐ g ∂(normLGFLaw p.d), S18UnitSpeedGeodesicInput (Ecan g).toExtMetric ∧
      LowerSemicontinuous (fun q : Space p.d × Space p.d => (Ecan g).toExtMetric q) ∧
      S16RationalBufferedBoxInput (Ecan g).toExtMetric ∧
      S16LocalRationalDensityInput (Ecan g).toExtMetric) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ g ∂(normLGFLaw p.d), ∀ (U : Set (Space p.d)), IsOpen U →
      IsConnected U → ∀ (ports : Finset (Space p.d)),
      (∀ x ∈ ports, x ∈ U ∧ (Ecan g).toExtMetric.Nonsingular x) → ∀ δ : ℝ, 0 < δ →
      ∃ T : Set (Space p.d), (∀ x ∈ ports, x ∈ T) ∧ IsCompact T ∧ T ⊆ U ∧
        ∀ V : Set (Space p.d), T ⊆ V →
          Nonempty (S20MarkedTree (Ecan g).toExtMetric (Dcomp g).toExtMetric V T c₀ δ) := by
  obtain ⟨K, hK, hblock⟩ := s20AnnularBlockInput_holds p Ecan Dcomp hE hD hQ hN
  refine ⟨K, hK, ?_⟩
  filter_upwards [s20_ae_protected_trees p.dimension hK hblock hmom hocc hsample] with g hg
  intro U hU hUc ports hports δ hδ
  obtain ⟨T, hT1, hT2, hT3, -, -, hT4⟩ := hg U hU hUc ports hports δ hδ
  exact ⟨T, hT1, hT2, hT3, fun V hV => ⟨(hT4 V hV).choose⟩⟩

/-! ### Without a strict discrepancy the target is false -/

/-- **No mark without discrepancy.** If `c₀ D ≤ E` everywhere on a sample, the local detour
property at `(w, r)` excludes every relevant geodesic piece there: its mark would need
`c₀ a ≤ c₀ D(R u, R v) ≤ E(R u, R v) ≤ E.len R u v < c₀ a`. -/
theorem s20blk_no_relevant_of_noDisc {E D : ExtMetric (Space d)} {c₀ K s r : ℝ} {w : Space d}
    (hdisc : ∀ x y, ENNReal.ofReal c₀ * D (x, y) ≤ E (x, y))
    (h : S20LocalDetours E D c₀ K s w r) {J : ℝ → Space d} {c e t : ℝ}
    (hJ : S20GeodesicPiece E J c e) (ht : t ∈ Ioo c e) (hin : J t ∈ obox w r)
    (hc : J c ∉ obox w (4 * r)) (he : J e ∉ obox w (4 * r)) : False := by
  obtain ⟨R, sm, sp, u, v, a, -, -, -, -, -, -, -, -, -, -, -, -, -, huv, -, ha, hmid, hmark⟩ :=
    h J c e hJ t ht hin hc he
  have h1 : E (R u, R v) ≤ E.len R u v := E.le_len R huv.le
  have h2 : ENNReal.ofReal (c₀ * a) ≤ ENNReal.ofReal c₀ * D (R u, R v) := by
    rw [ENNReal.ofReal_mul' ha.le]
    exact mul_le_mul_right hmark.le _
  exact lt_irrefl _ ((h2.trans ((hdisc _ _).trans h1)).trans_lt hmid)

/-- **The grid consequence of the target excludes every geodesic piece without discrepancy.**
If `c₀ D ≤ E` everywhere and the grid detour property (H1) of SV-20.9 holds, the sample has no
finite geodesic piece at all: at the nearest grid center of an interior point every candidate
radius is crossed by the piece itself. -/
theorem s20blk_no_piece_of_gridDetours {E D : ExtMetric (Space d)} {c₀ K : ℝ}
    {sc : ℝ → Space d → ℝ} (hdisc : ∀ x y, ENNReal.ofReal c₀ * D (x, y) ≤ E (x, y))
    (hgrid : S20GridDetours E D c₀ K sc) {J : ℝ → Space d} {c e : ℝ}
    (hJ : S20GeodesicPiece E J c e) : False := by
  have hce : c < e := hJ.1
  set t : ℝ := (c + e) / 2 with htdef
  have ht : t ∈ Ioo c e := ⟨by linarith, by linarith⟩
  set x : Space d := J t with hxdef
  have hsep : ∀ y, y ∈ Icc c e → y ≠ t → ∃ ρ > 0, J y ∉ obox x ρ := by
    intro y hy hyt
    have hne : J y ≠ x := fun h => hyt (hJ.2.2.2.1 hy ⟨ht.1.le, ht.2.le⟩ h)
    obtain ⟨i, hi⟩ : ∃ i, J y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hne (by ext i; exact hall i)
    exact ⟨|J y i - x i|, abs_pos.mpr (sub_ne_zero.mpr hi), fun hmem => lt_irrefl _ (hmem i)⟩
  obtain ⟨ρc, hρc, hc⟩ := hsep c ⟨le_rfl, hce.le⟩ ht.1.ne
  obtain ⟨ρe, hρe, he⟩ := hsep e ⟨hce.le, le_rfl⟩ ht.2.ne'
  set ρ : ℝ := min ρc ρe with hρdef
  have hρ : 0 < ρ := lt_min hρc hρe
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ i, |x i| + 1 ≤ R := by
    refine ⟨⌈‖x‖⌉₊ + 1, fun i => ?_⟩
    have h1 : |x i| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x i
      rwa [Real.norm_eq_abs] at this
    have h2 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, 5 * (1 / 2 : ℝ) ^ n < ρ := by
    have hlim : Tendsto (fun n : ℕ => 5 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 5
      simpa using this
    exact hlim.eventually (gt_mem_nhds hρ)
  obtain ⟨n, hn1, hn2⟩ := ((hgrid R).and hsmall).exists
  obtain ⟨w, hw, hxw⟩ := s20_grid_point n x
  have hpow : (1 / 2 : ℝ) ^ (2 * n) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmesh : s20mesh n / 2 = (1 / 2 : ℝ) ^ (2 * n) / 32 := by rw [s20mesh]; ring
  have hpos2 : (0 : ℝ) < (1 / 2) ^ (2 * n) := by positivity
  have hwR : ∀ i, |w i| ≤ R := fun i => by
    have h1 := hxw i
    have h2 := hR i
    have h3 : |w i| ≤ |x i| + |x i - w i| := by
      calc |w i| = |x i - (x i - w i)| := by ring_nf
        _ ≤ |x i| + |x i - w i| := abs_sub _ _
    have h4 : (1 / 2 : ℝ) ^ (2 * n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hmesh] at h1
    linarith
  obtain ⟨m, hm1, hm2, hloc⟩ := hn1 w hw hwR
  have hr_le : s20rad m ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
  have hr_ge : (1 / 2 : ℝ) ^ (2 * n) ≤ s20rad m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
  have hin : J t ∈ obox w (s20rad m) := fun i => by
    have h1 := hxw i
    rw [hmesh] at h1
    have h2 : |J t i - w i| = |x i - w i| := rfl
    rw [h2]
    linarith
  have hout : ∀ y, J y ∉ obox x ρ → J y ∉ obox w (4 * s20rad m) := by
    intro y hy hmem
    apply hy
    have h1 := s20_obox_shift hxw hmem
    intro i
    have h2 := h1 i
    rw [hmesh] at h2
    linarith
  have hcρ : J c ∉ obox x ρ := fun h => hc fun i => (h i).trans_le (min_le_left _ _)
  have heρ : J e ∉ obox x ρ := fun h => he fun i => (h i).trans_le (min_le_right _ _)
  exact s20blk_no_relevant_of_noDisc hdisc hloc hJ ht hin (hout c hcρ) (hout e heρ)

/-- **The target forces discrepancy wherever geodesics exist.** Under `S20AnnularBlockInput`,
almost surely: if `c₀ D ≤ E` everywhere then the sample has no finite geodesic piece. -/
theorem s20_annularBlock_noDisc_no_pieces {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {c₀ K : ℝ} {sc : Ω → ℝ → Space d → ℝ}
    (hblock : S20AnnularBlockInput P E D c₀ K sc) :
    ∀ᵐ ω ∂P, (∀ x y, ENNReal.ofReal c₀ * D ω (x, y) ≤ E ω (x, y)) →
      ∀ (J : ℝ → Space d) (c e : ℝ), ¬ S20GeodesicPiece (E ω) J c e := by
  filter_upwards [s20_ae_gridDetours hblock] with ω hω hdisc J c e hJ
  exact s20blk_no_piece_of_gridDetours hdisc hω hJ

/-- **Named fact (not proved here; Proposition 12.7 / the geodesic clause of Theorem 1.2).**
Finite canonical geodesic pieces exist with positive outer probability. -/
def S20CanonicalGeodesicPieces (p : Parameters) (Ecan : Rule p) : Prop :=
  ¬ ∀ᵐ g ∂(normLGFLaw p.d), ∀ (J : ℝ → Space p.d) (c e : ℝ),
    ¬ S20GeodesicPiece (Ecan g).toExtMetric J c e

/-- **FALSE as typed for the strong competitor `Dcomp = Ecan`.** For the canonical rule paired
with itself (a strong competitor of itself), at every mark ratio `c₀ ≤ 1`, every cost `K` and
every unit `sc`, `S20AnnularBlockInput` fails once finite canonical geodesic pieces exist with
positive outer probability. -/
theorem s20AnnularBlockInput_canonical_self_false (p : Parameters) (Ecan : Rule p) {c₀ K : ℝ}
    (hc₀ : c₀ ≤ 1) {sc : Distribution p.d → ℝ → Space p.d → ℝ}
    (hgeo : S20CanonicalGeodesicPieces p Ecan) :
    ¬ S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) c₀ K sc := by
  intro hblock
  apply hgeo
  filter_upwards [s20_annularBlock_noDisc_no_pieces hblock] with g hg
  exact hg fun x y => mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc₀)

/-- The named fact `S20CanonicalGeodesicPieces` from hypotheses the consumer already carries:
a strong rule whose samples have unit-speed geodesics almost surely (`S18UnitSpeedGeodesicInput`,
the first conjunct of `s20_ae_protected_trees`'s `hsample`) has finite geodesic pieces almost
surely. Two disjoint unit balls are at finite internal distance (`PreStrong.set_finite`), so two
distinct points are at finite distance, and the geodesic between them is a piece. -/
theorem s20_canonicalGeodesicPieces_of_geodesics (p : Parameters) (Ecan : Rule p)
    (hE : Strong p Ecan)
    (hgeo : ∀ᵐ g ∂(normLGFLaw p.d), S18UnitSpeedGeodesicInput (Ecan g).toExtMetric) :
    S20CanonicalGeodesicPieces p Ecan := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := normLGFLaw p.d
  have hd0 : 0 < p.d := by omega
  set i0 : Fin p.d := ⟨0, hd0⟩
  set z : Space p.d := EuclideanSpace.single i0 (3 : ℝ) with hzdef
  have hz : ‖z‖ = 3 := by rw [hzdef, PiLp.norm_single]; norm_num
  set K₁ : Set (Space p.d) := Metric.closedBall 0 1
  set K₂ : Set (Space p.d) := Metric.closedBall z 1
  have hnt : ∀ c : Space p.d, (Metric.closedBall c 1).Nontrivial := by
    intro c
    refine ⟨c, Metric.mem_closedBall_self zero_le_one, c + EuclideanSpace.single i0 (1 : ℝ),
      ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single]
      norm_num
    · intro h
      have h' : EuclideanSpace.single i0 (1 : ℝ) = 0 := by
        have := congrArg (fun y => y - c) h
        simpa using this.symm
      have := congrArg (fun y : Space p.d => y i0) h'
      simp at this
  have hdisj : Disjoint K₁ K₂ := by
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_comm, dist_eq_norm, sub_zero, hz]
    norm_num
  have hfin := hE.2.1.set_finite μ id hplus ⊤ (by simpa using isConnected_univ) K₁ K₂
    (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    ((convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    ((convex_closedBall _ _).isConnected ⟨z, Metric.mem_closedBall_self zero_le_one⟩)
    (hnt 0) (hnt z) (fun _ _ => trivial) (fun _ _ => trivial) hdisj
  intro hnone
  obtain ⟨g, hg1, hg2, hg3⟩ := (hfin.and (hgeo.and hnone)).exists
  simp only [internalSetDist, id] at hg1
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp hg1
  obtain ⟨hxK, hx⟩ := iInf_lt_iff.mp hx
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hx
  obtain ⟨hyK, hy⟩ := iInf_lt_iff.mp hy
  set E := (Ecan g).toExtMetric
  have hxy : x ≠ y := fun h => hdisj.ne_of_mem hxK hyK h
  have hEfin : E (x, y) < ∞ := by
    refine lt_of_le_of_lt ?_ hy
    have := LQGMetric.MetricGeometry.edist_le_internalEDist
      ((Ecan g).toExtMetric.pt '' ((⊤ : TopologicalSpace.Opens (Space p.d)) : Set (Space p.d)))
      ((Ecan g).toExtMetric.pt x) ((Ecan g).toExtMetric.pt y)
    simpa [internal, ExtMetric.edist_pt] using this
  obtain ⟨J, hJ, -, -⟩ := s20_unitGeodesic_of_input hg2 hEfin
  have hpos : 0 < (E (x, y)).toReal := by
    apply ENNReal.toReal_pos _ hEfin.ne
    intro h0
    exact hxy ((E.eq_zero_iff x y).mp h0)
  exact hg3 J 0 _ (hJ.piece le_rfl hpos le_rfl)

/-- **The consumer's own hypotheses refute the self pair.** For `Dcomp = Ecan` and `c₀ ≤ 1`, the
block input contradicts the a.s. geodesic input that `s20_ae_protected_trees` also assumes. -/
theorem s20AnnularBlockInput_canonical_self_false' (p : Parameters) (Ecan : Rule p)
    (hE : Strong p Ecan)
    (hgeo : ∀ᵐ g ∂(normLGFLaw p.d), S18UnitSpeedGeodesicInput (Ecan g).toExtMetric)
    {c₀ K : ℝ} (hc₀ : c₀ ≤ 1) {sc : Distribution p.d → ℝ → Space p.d → ℝ} :
    ¬ S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) c₀ K sc :=
  s20AnnularBlockInput_canonical_self_false p Ecan hc₀
    (s20_canonicalGeodesicPieces_of_geodesics p Ecan hE hgeo)

open Interfaces S11 in
/-- **Geodesics of a canonical rule, almost surely, from `0 < Q` alone**: bounded balls
(`I13CanonicalBoundedBallsInput_holdsA`, through §9's transfer inputs) and the length property
(`i16_ae_isLength_of_preStrong`) give `S18UnitSpeedGeodesicInput` (`i11_unitSpeedGeodesic_of_balls`),
as in S20-GeoOcc's `s20GeodesicOccupationInput_holds`. -/
theorem s20blk_ae_unitSpeedGeodesic (p : Parameters) (hQ : 0 < Q p) {Ecan : Rule p}
    (hCan : Canonical p Ecan) (hpre : PreStrong p Ecan) :
    ∀ᵐ g ∂(normLGFLaw p.d), S18UnitSpeedGeodesicInput (Ecan g).toExtMetric := by
  have H := S01.s09_xferS11InputsA_holds p hQ
    (S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ))
  filter_upwards [I13CanonicalBoundedBallsInput_holdsA H Ecan hCan,
    i16_ae_isLength_of_preStrong hpre] with g hB hL
  exact i11_unitSpeedGeodesic_of_balls (Ecan g) hL hB

/-- **FALSE as typed, unconditionally (from `0 < Q`).** For a canonical strong rule paired with
itself — a strong competitor of itself — `S20AnnularBlockInput` fails at every mark ratio
`c₀ ≤ 1`, every cost `K` and every unit `sc`. -/
theorem s20AnnularBlockInput_canonical_self_false_of_Q (p : Parameters) (hQ : 0 < Q p)
    (Ecan : Rule p) (hCan : Canonical p Ecan) (hE : Strong p Ecan) {c₀ K : ℝ} (hc₀ : c₀ ≤ 1)
    {sc : Distribution p.d → ℝ → Space p.d → ℝ} :
    ¬ S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) c₀ K sc :=
  s20AnnularBlockInput_canonical_self_false' p Ecan hE
    (s20blk_ae_unitSpeedGeodesic p hQ hCan hE.2.1) hc₀

/-! ### The corrected form: the strict-discrepancy premise under which §20 is used -/

/-- **The named hypothesis in its corrected (template) form.** Lemma 13.39 in normalized
coordinates for the canonical rule against every strong competitor, at every optimal constant `C`,
under a positive-probability strict-discrepancy template `τ` (the premise under which field 3 and
Theorem 13.46 use §20; Lemma 13.39's own premise "a strict local mark … has positive
probability", text 4712), at every mark ratio `c₀` above the template's ratio (text 5051:
`c'' < c_mark`). Same premise as S20-Detour's `S20CertifiedDetourBoundTemplateInput`. At
`Dcomp = Ecan` the premise is null (S20-Detour's `s20_template_null_self`), so this form asks
nothing of the self pair, where the target is false (`s20AnnularBlockInput_canonical_self_false'`). -/
def S20NormalizedLocalDetourTemplateInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, Interfaces.I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ) →
        ∀ c₀ : ℝ, ((τ.2.2.1 : ℚ) : ℝ) < c₀ → S20NormalizedLocalDetourInput p Ecan Dcomp c₀

/-- **S20-Block, corrected form (what the consumer needs).** Under the strict-discrepancy template
premise, `S20AnnularBlockInput` holds for the canonical rule and the strong competitor at every
mark ratio above the template ratio, from the template form of Lemma 13.39. -/
theorem s20AnnularBlockInput_holds_template (p : Parameters)
    (hN : S20NormalizedLocalDetourTemplateInput p) (Ecan : Rule p) (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) (hNorm : Normalized Ecan) (Dcomp : Rule p) (hD : Strong p Dcomp)
    {C : ℝ} (hopt : Interfaces.I15OptimalConstant p Ecan Dcomp C) (τ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ))
    {c₀ : ℝ} (hc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧ S20AnnularBlockInput (normLGFLaw p.d)
      (fun g => (Ecan g).toExtMetric) (fun g => (Dcomp g).toExtMetric) c₀ K
      (fun g r z => s21Unit p r z g) :=
  s20AnnularBlockInput_holds p Ecan Dcomp hE hD hE.1
    (hN Ecan hCan hE hNorm Dcomp hD C hopt τ hτ c₀ hc₀)

end PositiveQMetric

#print axioms PositiveQMetric.s20blk_localDetours_of_scaled
#print axioms PositiveQMetric.s20blk_rescaled_local
#print axioms PositiveQMetric.s20_annularBlock_of_localEvents
#print axioms PositiveQMetric.s20_localDetours_compl_le
#print axioms PositiveQMetric.s20AnnularBlockInput_holds_of_uniform
#print axioms PositiveQMetric.s20_localDetourInput_of_normalized
#print axioms PositiveQMetric.s20_certifiedDetourBound_of_normalized
#print axioms PositiveQMetric.s20AnnularBlockInput_holds
#print axioms PositiveQMetric.s20_ae_protected_trees_canonical
#print axioms PositiveQMetric.s20blk_no_piece_of_gridDetours
#print axioms PositiveQMetric.s20_annularBlock_noDisc_no_pieces
#print axioms PositiveQMetric.s20AnnularBlockInput_canonical_self_false
#print axioms PositiveQMetric.s20_canonicalGeodesicPieces_of_geodesics
#print axioms PositiveQMetric.s20AnnularBlockInput_canonical_self_false'
#print axioms PositiveQMetric.s20AnnularBlockInput_holds_template
#print axioms PositiveQMetric.s20blk_ae_unitSpeedGeodesic
#print axioms PositiveQMetric.s20AnnularBlockInput_canonical_self_false_of_Q
