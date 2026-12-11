import ParameterizedWalk.Coupling.InputBridges
import ParameterizedWalk.Revised.FullSupport

/-!
# The setting of §6 of the revised paper (packet PW2-S6)

Revised paper of 7 Dec 2026, §6, PDF p. 39 (text lines 2378–2394): "Let `U` and `D` be bounded domains in `ℝ^d` with
`B_1(0) ⋐ U ⋐ D`. We fix an admissible measure `µ` on `D` … We also fix a sequence of orthogonal tiling graphs `{G_n}`
covering `D` with zero perimeter at `∞` such that `lim_n sup_{v ∈ V_n} diam(P_v) = 0` and the hypotheses of one of
Theorems 1.8, 1.9 and 1.11 hold. … Let `(B_t)` be a speed-2 Brownian motion and `A` the PCAF of `B` with Revuz measure `µ`.
Let `T = inf{t : B_t ∉ B_1(0)}`. For `z ∈ B_1(0)` and `n ≥ 1` let `z^n` be a closest vertex in `V_n[B_1(0)]` to `z` (break
ties by the enumeration of `V_n`). If the minimum is not attained, choose the first vertex in `V_n[B_1(0)]` in that
enumeration within `2ε_n` of `z`. … Let `X^n` denote the jump process of the continuous-time random walk reflected off of
`∞` on `(V̄_n[U], Ē_n[U])` with conductances `a(v, w)` and rate function `π(v)/µ(P_v)` … Define
`T^n := inf{t ≥ 0 : X^n_t ∈ ∂V_n[B_1(0)]}`."

Everything is stated for a general ball `B_R(x₀)` in place of `B_1(0)` (Remark 6.1).

* `Setup d x₀ R U D`: the domains (`B_R(x₀) ⋐ U ⋐ D`, `U`, `D` bounded domains, `d ≥ 2`);
* `Setup.jointHypotheses`, `Setup.inputs`, `Setup.lebesgueInputs`: the setting gives the hypotheses `JointHypotheses` of the
  §6 results of the old project, and their inputs (L), (C1)–(C4) are discharged (`lInftyInput_holds`,
  `ballExitInputs_holds`, `cor912Input_holds`), with the full support of the PCAF derived from admissibility (ruling W39);
* `ballStart`: the printed start rule `z ↦ z^n` (closest vertex of `V[B]`, ties and the non-attained case by the enumeration
  `e`), with `ballStart_eq_some_iff`, `edist_ballStart_le`, `exists_ballStart_eq_some`, `eventually_ballStart`;
* `exists_pos_forall_edist_lt_of_seq`: sequential continuity on a compact set gives uniform closeness (used for the
  "`z`-form" of Propositions 6.2, 6.5, Lemma 6.6 and Corollary 6.7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.S6

open BouRabeeGwynne ParameterizedWalk ReflectedWalk

variable {d : ℕ}

/-! ## The domains -/

/-- **The domains of §6** for the ball `B_R(x₀)` (the printed `B_1(0)` is `x₀ = 0`, `R = 1`): `d ≥ 2` (§1.3), `R > 0`,
`U` and `D` bounded domains (open, connected) with `B_R(x₀) ⋐ U ⋐ D` (for bounded sets of `ℝ^d`, `A ⋐ B` iff
`closure A ⊆ B`). -/
structure Setup (d : ℕ) (x₀ : Euc d) (R : ℝ) (U D : Set (Euc d)) : Prop where
  two_le : 2 ≤ d
  radius_pos : 0 < R
  isOpen_U : IsOpen U
  isConnected_U : IsConnected U
  bounded_U : Bornology.IsBounded U
  isOpen_D : IsOpen D
  isConnected_D : IsConnected D
  bounded_D : Bornology.IsBounded D
  closure_ball_subset : closure (ball x₀ R) ⊆ U
  closure_U_subset : closure U ⊆ D

/-- The case split of the old project (blueprint W4 (A)/(B)) that the conditions of Theorems 1.8, 1.9, 1.11 give
(`Paper.section7Conditions_case`). -/
def CaseHyp (G : ℕ → OrthogonalTiling d) (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
    ((∀ n, Finite (G n).V) ∧ ShapeCondition G)

namespace Setup

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} (hS : Setup d x₀ R U D)
include hS

theorem ball_subset_U : ball x₀ R ⊆ U := subset_closure.trans hS.closure_ball_subset

theorem U_subset_D : U ⊆ D := subset_closure.trans hS.closure_U_subset

theorem closure_ball_subset_D : closure (ball x₀ R) ⊆ D := hS.closure_ball_subset.trans hS.U_subset_D

theorem ball_subset_D : ball x₀ R ⊆ D := subset_closure.trans hS.closure_ball_subset_D

theorem closedBall_subset_U : closedBall x₀ R ⊆ U := by
  rw [← closure_ball x₀ hS.radius_pos.ne']
  exact hS.closure_ball_subset

/-- Room around the closed ball inside `U`. -/
theorem exists_cthickening_subset : ∃ r₀ : ℝ, 0 < r₀ ∧ cthickening r₀ (closedBall x₀ R) ⊆ U :=
  (isCompact_closedBall x₀ R).exists_cthickening_subset_open hS.isOpen_U hS.closedBall_subset_U

/-- **The hypotheses of the old §6** (`JointHypotheses`, with the outer set `U`) from the printed setting: the full
support of the PCAF is derived from admissibility (ruling W39, `hasFullSupport_of_isAdmissible`). -/
theorem jointHypotheses {μ : Measure (Euc d)} (hμ : IsAdmissible D μ) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) (hcase : CaseHyp G D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ A) : JointHypotheses U D μ G A where
  two_le := hS.two_le
  isOpen_outer := hS.isOpen_U
  isConnected_outer := hS.isConnected_U
  bounded_outer := hS.bounded_U
  isOpen_D := hS.isOpen_D
  bounded_D := hS.bounded_D
  closure_subset := hS.closure_U_subset
  admissible := hμ
  tilings := hG
  pcaf := hA
  fullSupport := hasFullSupport_of_isAdmissible hS.two_le hS.isOpen_D hS.bounded_D hμ hA
  case := hcase

/-- **The inputs of §6** (blueprint (L), (C1)–(C4)), discharged in the printed setting: there is a decay exponent `δ̄ < 1`
of `µ` and, with `α = 1 - δ̄`, the `L^∞` input (L) (Paper Thms 5.4, 5.5, Prop 5.2 on balls), (C1) (Lemma 9.10), (C2)
(Lemma 9.14), (C3) (Lemmas 9.3, 9.4) and (C4) (Cor 9.12) hold. -/
theorem inputs {μ : Measure (Euc d)} (hμ : IsAdmissible D μ) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) (hcase : CaseHyp G D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ A) :
    ∃ (δd Cd : ℝ) (α : ℝ≥0), μ Dᶜ = 0 ∧ 0 < δd ∧ DecayCondition D μ δd Cd ∧
      LInftyOnBalls G hG.locallyFinite U μ α ∧ FeynmanKacOnBalls D μ A α ∧ ExitLaplaceStability D A ∧
      ExitClockBounded D A ∧ (∀ (c : Euc d) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ D → ExitLawContinuous A c ρ) ∧
      ((μ = volume.restrict D ∧ FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α ∧
        ExitLaplaceStability D (lebesguePCAF D) ∧ ExitClockBounded D (lebesguePCAF D)) ∨ (∀ n, Finite (G n).V)) := by
  have hJ := hS.jointHypotheses hμ hG hcase hA
  obtain ⟨hμD, ⟨δ₀, C₀, hdec₀⟩, -⟩ := hμ
  have hδd1 : max δ₀ (1 / 2) < 1 := max_lt hdec₀.2.1 (by norm_num)
  have hdec : DecayCondition D μ (max δ₀ (1 / 2)) C₀ := DecayCondition.mono_delta hdec₀ (le_max_left _ _) hδd1
  have hδd : 0 < max δ₀ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hL := lInftyInput_holds d U D μ G A hJ _ C₀ hδd hdec
  obtain ⟨hC1, hC2, hC3⟩ := ballExitInputs_holds d D μ A hJ.two_le hJ.isOpen_D hJ.bounded_D hJ.admissible hJ.pcaf
    hJ.fullSupport _ C₀ hδd hdec
  refine ⟨_, C₀, _, hμD, hδd, hdec, hL, hC1, hC2, hC3, fun c ρ hρ hcl => ?_, ?_⟩
  · intro zs z hzs hz
    exact cor912Input_holds d D μ A hJ.two_le hJ.isOpen_D hJ.bounded_D hJ.admissible hJ.pcaf hJ.fullSupport c ρ hρ
      hcl c rfl zs z hzs hz
  · rcases hcase with ⟨hμL, -⟩ | ⟨hfin, -⟩
    · left
      refine ⟨hμL, ?_⟩
      have hdec' : DecayCondition D (volume.restrict D) (max δ₀ (1 / 2)) C₀ := hμL ▸ hdec
      exact ballExitInputs_holds d D (volume.restrict D) (lebesguePCAF D) hJ.two_le hJ.isOpen_D hJ.bounded_D
        (isAdmissible_volume_restrict hJ.isOpen_D) (isRevuzPCAF_lebesguePCAF hJ.isOpen_D)
        (hasFullSupport_lebesguePCAF hJ.isOpen_D) _ C₀ hδd hdec'
    · exact Or.inr hfin

/-- The inputs (C1)–(C3) for Lebesgue measure and its PCAF `A_t = t ∧ τ_D`, with every Hölder exponent `α ≤ 1/2`
(decay exponent `δ̄ = 1/2` of `λ_D`). -/
theorem lebesgueInputs :
    FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) (1 - (1 / 2 : ℝ)).toNNReal ∧
      ExitLaplaceStability D (lebesguePCAF D) ∧ ExitClockBounded D (lebesguePCAF D) := by
  have hdec := decayCondition_volume_restrict (d := d) D
  have hdec' : DecayCondition D (volume.restrict D) (1 / 2) (volume (ball (0 : Euc d) 1)).toReal :=
    DecayCondition.mono_delta hdec (by norm_num) (by norm_num)
  exact ballExitInputs_holds d D (volume.restrict D) (lebesguePCAF D) hS.two_le hS.isOpen_D hS.bounded_D
    (isAdmissible_volume_restrict hS.isOpen_D) (isRevuzPCAF_lebesguePCAF hS.isOpen_D)
    (hasFullSupport_lebesguePCAF hS.isOpen_D) _ _ (by norm_num) hdec'

end Setup

/-! ## The start rule -/

section StartRule

variable (T : OrthogonalTiling d) (B : Set (Euc d))

/-- The closest vertices of `V[B]` to `z` (vertices of `V[B]` at which `‖v - z‖` attains its minimum over `V[B]`). -/
def ballClosest (z : Euc d) : Set T.V :=
  {v | v ∈ cellsMeeting T B ∧ ∀ w ∈ cellsMeeting T B, dist (T.pos v) z ≤ dist (T.pos w) z}

/-- The vertices of `V[B]` within twice the mesh size `ε = sup_v diam(P_v)` of `z`. -/
def ballNear (z : Euc d) : Set T.V :=
  {v | v ∈ cellsMeeting T B ∧ edist (T.pos v) z ≤ 2 * T.mesh}

open Classical in
/-- **The start rule of §6** (PDF p. 39): `z^n` is a closest vertex of `V_n[B]` to `z`, ties broken by the enumeration `e`
of `V_n` (least value of `e`); if the minimum is not attained, the first vertex (least value of `e`) of `V_n[B]` within twice
the mesh size of `z`. `none` if neither exists (which does not happen for `z ∈ B`: `exists_ballStart_eq_some`). -/
noncomputable def ballStart (e : T.V → ℕ) (z : Euc d) : Option T.V :=
  if h : (ballClosest T B z).Nonempty then some (Function.argminOn (fun v : T.V => e v) _ h)
  else if h' : (ballNear T B z).Nonempty then some (Function.argminOn (fun v : T.V => e v) _ h')
  else none

variable {T B}

theorem ballStart_of_nonempty {e : T.V → ℕ} {z : Euc d} (h : (ballClosest T B z).Nonempty) :
    ∃ v, ballStart T B e z = some v ∧ v ∈ ballClosest T B z ∧ ∀ w ∈ ballClosest T B z, e v ≤ e w := by
  classical
  refine ⟨Function.argminOn (fun v : T.V => e v) _ h, ?_, Function.argminOn_mem _ _ h,
    fun w hw => Function.argminOn_le (fun v : T.V => e v) _ hw⟩
  simp [ballStart, h]

theorem ballStart_of_empty {e : T.V → ℕ} {z : Euc d} (h : ¬ (ballClosest T B z).Nonempty)
    (h' : (ballNear T B z).Nonempty) :
    ∃ v, ballStart T B e z = some v ∧ v ∈ ballNear T B z ∧ ∀ w ∈ ballNear T B z, e v ≤ e w := by
  classical
  refine ⟨Function.argminOn (fun v : T.V => e v) _ h', ?_, Function.argminOn_mem _ _ h',
    fun w hw => Function.argminOn_le (fun v : T.V => e v) _ hw⟩
  simp [ballStart, h, h']

/-- **The start rule is the printed one**: for an enumeration (injective `e`), `ballStart T B e z = some v` iff `v` is the
closest vertex of `V[B]` to `z` that comes first in the enumeration, or, if no closest vertex exists, the first vertex of
`V[B]` within twice the mesh size of `z`. -/
theorem ballStart_eq_some_iff {e : T.V → ℕ} (he : Function.Injective e) {z : Euc d} {v : T.V} :
    ballStart T B e z = some v ↔
      ((ballClosest T B z).Nonempty ∧ v ∈ ballClosest T B z ∧ ∀ w ∈ ballClosest T B z, e v ≤ e w) ∨
      (¬ (ballClosest T B z).Nonempty ∧ v ∈ ballNear T B z ∧ ∀ w ∈ ballNear T B z, e v ≤ e w) := by
  have huniq : ∀ {S : Set T.V} {a b : T.V}, a ∈ S → b ∈ S → (∀ w ∈ S, e a ≤ e w) → (∀ w ∈ S, e b ≤ e w) → a = b :=
    fun ha hb hle₁ hle₂ => he (le_antisymm (hle₁ _ hb) (hle₂ _ ha))
  by_cases h : (ballClosest T B z).Nonempty
  · obtain ⟨v₀, hv₀, hm, hle⟩ := ballStart_of_nonempty (e := e) h
    rw [hv₀]
    constructor
    · rintro ⟨⟩
      exact Or.inl ⟨h, hm, hle⟩
    · rintro (⟨-, hv, hvle⟩ | ⟨hne, -⟩)
      · rw [huniq hm hv hle hvle]
      · exact absurd h hne
  · by_cases h' : (ballNear T B z).Nonempty
    · obtain ⟨v₀, hv₀, hm, hle⟩ := ballStart_of_empty (e := e) h h'
      rw [hv₀]
      constructor
      · rintro ⟨⟩
        exact Or.inr ⟨h, hm, hle⟩
      · rintro (⟨hne, -⟩ | ⟨-, hv, hvle⟩)
        · exact absurd hne h
        · rw [huniq hm hv hle hvle]
    · have hnone : ballStart T B e z = none := by
        classical
        simp [ballStart, h, h']
      rw [hnone]
      constructor
      · intro hc
        cases hc
      · rintro (⟨hne, -⟩ | ⟨-, hv, -⟩)
        · exact absurd hne h
        · exact absurd ⟨v, hv⟩ h'

/-- The start is a vertex of `V[B]`. -/
theorem ballStart_mem {e : T.V → ℕ} {z : Euc d} {v : T.V} (hv : ballStart T B e z = some v) : v ∈ cellsMeeting T B := by
  by_cases h : (ballClosest T B z).Nonempty
  · obtain ⟨v', hv', hm, -⟩ := ballStart_of_nonempty (e := e) h
    rw [hv] at hv'
    cases hv'
    exact hm.1
  · by_cases h' : (ballNear T B z).Nonempty
    · obtain ⟨v', hv', hm, -⟩ := ballStart_of_empty (e := e) h h'
      rw [hv] at hv'
      cases hv'
      exact hm.1
    · have hnone : ballStart T B e z = none := by
        classical
        simp [ballStart, h, h']
      rw [hnone] at hv
      cases hv

/-- For `z ∈ B` (open, covered with zero perimeter) there is a vertex of `V[B]` within twice the mesh of `z` ("such vertices
exist since nonsingular points of `B_1(0)` are dense and their cells have diameter at most `ε_n`"). -/
theorem ballNear_nonempty (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T B) (hBo : IsOpen B) {z : Euc d} (hz : z ∈ B)
    (hmesh : T.mesh ≠ ⊤) : (ballNear T B z).Nonempty := by
  obtain ⟨v, hv, hle⟩ := exists_mem_cellsMeeting_edist_le_two_mesh T hd hZ hBo hz hmesh
  exact ⟨v, hv, hle⟩

/-- **The start rule is well defined** for `z ∈ B`. -/
theorem exists_ballStart_eq_some (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T B) (hBo : IsOpen B) (e : T.V → ℕ)
    {z : Euc d} (hz : z ∈ B) (hmesh : T.mesh ≠ ⊤) : ∃ v, ballStart T B e z = some v := by
  by_cases h : (ballClosest T B z).Nonempty
  · obtain ⟨v, hv, -⟩ := ballStart_of_nonempty (e := e) h
    exact ⟨v, hv⟩
  · obtain ⟨v, hv, -⟩ := ballStart_of_empty (e := e) h (ballNear_nonempty hd hZ hBo hz hmesh)
    exact ⟨v, hv⟩

/-- **The start `z^n` is within `2ε_n` of `z`.** -/
theorem edist_ballStart_le (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T B) (hBo : IsOpen B) {e : T.V → ℕ}
    {z : Euc d} (hz : z ∈ B) (hmesh : T.mesh ≠ ⊤) {v : T.V} (hv : ballStart T B e z = some v) :
    edist (T.pos v) z ≤ 2 * T.mesh := by
  obtain ⟨w, hw⟩ := ballNear_nonempty hd hZ hBo hz hmesh
  by_cases h : (ballClosest T B z).Nonempty
  · obtain ⟨v', hv', hm, -⟩ := ballStart_of_nonempty (e := e) h
    rw [hv] at hv'
    cases hv'
    have h1 : dist (T.pos v) z ≤ dist (T.pos w) z := hm.2 w hw.1
    calc edist (T.pos v) z ≤ edist (T.pos w) z := by
          rw [edist_dist, edist_dist]
          exact ENNReal.ofReal_le_ofReal h1
      _ ≤ 2 * T.mesh := hw.2
  · obtain ⟨v', hv', hm, -⟩ := ballStart_of_empty (e := e) h ⟨w, hw⟩
    rw [hv] at hv'
    cases hv'
    exact hm.2

end StartRule

/-- **The start rule along the sequence**: for all large `n` and all `z ∈ B_R(x₀)`, the rule gives a vertex `z^n` of
`V_n[B_R(x₀)]`, and every such vertex is within `2ε_n` of `z` (`ε_n` the mesh, finite for large `n`). -/
theorem eventually_ballStart {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} (hS : Setup d x₀ R U D)
    {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D) (e : (n : ℕ) → (G n).V → ℕ) :
    ∀ᶠ n in atTop, (G n).mesh ≠ ⊤ ∧ ∀ z ∈ ball x₀ R, (∃ v, ballStart (G n) (ball x₀ R) (e n) z = some v) ∧
      ∀ v, ballStart (G n) (ball x₀ R) (e n) z = some v →
        v ∈ cellsMeeting (G n) (ball x₀ R) ∧ dist ((G n).pos v) z ≤ 2 * (G n).mesh.toReal := by
  filter_upwards [eventually_mesh_ne_top hG] with n hn
  have hZ : CoversWithZeroPerimeter (G n) (ball x₀ R) := (hG.covers n).mono hS.ball_subset_D
  refine ⟨hn, fun z hz => ⟨exists_ballStart_eq_some hS.two_le hZ isOpen_ball (e n) hz hn, fun v hv => ⟨ballStart_mem hv, ?_⟩⟩⟩
  have h := edist_ballStart_le hS.two_le hZ isOpen_ball hz hn hv
  rw [edist_dist] at h
  have h2 : (2 : ℝ≥0∞) * (G n).mesh = ENNReal.ofReal (2 * (G n).mesh.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hn]
    norm_num
  rw [h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-! ## Uniform closeness from sequential continuity -/

/-- **Sequential continuity on a compact set gives uniform closeness**: if `f` is sequentially continuous along sequences
of `K` (with limit anywhere), then for every `ε > 0` there is `ρ > 0` with `edist (f y) (f z) < ε` for `y, z ∈ K`,
`dist y z < ρ`. -/
theorem exists_pos_forall_edist_lt_of_seq {α β : Type*} [PseudoMetricSpace α] [PseudoEMetricSpace β] {K : Set α}
    (hK : IsCompact K) {f : α → β}
    (hf : ∀ (zs : ℕ → α) (z : α), (∀ k, zs k ∈ K) → Tendsto zs atTop (𝓝 z) →
      Tendsto (fun k => f (zs k)) atTop (𝓝 (f z)))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ K, ∀ z ∈ K, dist y z < ρ → edist (f y) (f z) < ε := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, ∃ y ∈ K, ∃ z ∈ K, dist y z < 1 / ((k : ℝ) + 1) ∧ ε ≤ edist (f y) (f z) :=
    fun k => hcon _ (by positivity)
  choose ys hys zs hzs hdist hfar using hk
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hK.tendsto_subseq hys
  have hlimz : Tendsto (fun k => zs (φ k)) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    have h1 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hup : Tendsto (fun k => dist ((ys ∘ φ) k) y + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
      have := hlim.add h1
      rwa [zero_add] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => dist_nonneg) fun k => ?_
    calc dist (zs (φ k)) y ≤ dist (zs (φ k)) (ys (φ k)) + dist (ys (φ k)) y := dist_triangle _ _ _
      _ ≤ 1 / ((φ k : ℝ) + 1) + dist ((ys ∘ φ) k) y := by
          rw [dist_comm]
          exact add_le_add (hdist _).le le_rfl
      _ = dist ((ys ∘ φ) k) y + 1 / ((φ k : ℝ) + 1) := add_comm _ _
  have h1 := hf (fun k => ys (φ k)) y (fun k => hys _) hlim
  have h2 := hf (fun k => zs (φ k)) y (fun k => hzs _) hlimz
  have h3 : Tendsto (fun k => edist (f (ys (φ k))) (f (zs (φ k)))) atTop (𝓝 (edist (f y) (f y))) :=
    h1.edist h2
  rw [edist_self] at h3
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact absurd (hfar (φ k)) (not_le.2 hk)

end ParameterizedWalk.Revised.S6
