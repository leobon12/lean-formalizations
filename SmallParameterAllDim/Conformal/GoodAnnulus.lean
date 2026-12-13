import SmallParameterAllDim.Conformal.SmallScale
import SmallParameterAllDim.Conformal.Cover
import HigherDimLQGMetric.Sharp.CountableShell

/-!
# Good annuli for the Möbius conformal input (packet C13 of `blueprint/C.md`; [C] Lemma 4.4)

Source: the website note [C] = `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, §4.2, p. 13:
fix `α ∈ (1/2, 1)`, the shells `A(z, r) = A_{r/4, 4r}(z)` of (4.2), and

  `ℓ_{z,r} = D(∂B_{αr}(z), ∂B_r(z); A(z, r))`,   `m_{z,r} = sup_{u,v ∈ ∂B_{αr}(z)} D(u, v; A(z, r))`   (4.11).

**Lemma 4.4 (good annuli).** There is a deterministic `M < ∞`, chosen independently of `δ > 0`, such that for every
`δ > 0` and every compact set of centres in `U`, for all sufficiently small `r` the event `G_{z,r}`:

  `m_{z,r} ≤ M ℓ_{z,r}`  (4.12),   `E(u, v; A(z, r)) ≤ D(u, v; A(z, r)) + δ ℓ_{z,r}` for `u ∈ ∂B_{αr}(z)`, `v ∈ ∂B_r(z)`  (4.13)

has probability at least `p*`, uniformly over the centres; it is measurable with respect to (4.4); consequently the
half-balls of good annuli give the almost-sure coverings of Lemma 4.1.

Here `D = D_h`, and `E(·,·; A(z, r))` is the internal metric on the shell of the transported metric `E = D^ϕ`; by C5's
locality on subdomains (`internalWith_mobMetric`) it is `mobMetric D ϕ (A(z, r)) h̄ f` (the internal metric of
`D_{h̄+f}` on `ϕ(A(z, r))`, read in the coordinates of `U`).

## Lean statements (namespace `SmallParameterAllDim.Mob`)

* `gaEll`, `gaM` (the quantities (4.11)), `IsMobGoodAnnulus` (the event (4.12)–(4.13)).
* `aeEventIn_mobGoodAnnulus` — **measurability**: for every coupling of `ϕ` on `V` and every shell `A(z, r) ⊆ V`, the
  event is a.s. equal to an event of `fieldSigma0 h (ann z (r/4) (4r))`, the σ-algebra of the field on the shell modulo
  constants (the σ-algebra of C10's covering lemma `coverLemmaRd`; [C] (4.4) is converted by C10's
  `aeEventIn_of_recentredShell`). No smallness of `r` and no `Q = distExp` are needed.
* `mobGoodAnnulus_prob_of_smallScale` — **probability**, from C9's one-sided small-scale comparison `MobSmallScaleLE`
  (any `Q`): for every `p < 1` there is `M > 0` such that for every `δ > 0`, every map of the class, every compact set of
  centres `K₀ ⊆ V` there is `r₀ > 0` with: for **every** coupling (any probability space), every `z ∈ K₀`, every
  `r ∈ (0, r₀]`: the closed shell lies in `V`, the event is measurable as above, and `P(G_{z,r}) ≥ p`.
* **`mobGoodAnnulus_prob`** (the packet's named target): the same for every `d ≥ 2`, `ξ ∈ subcritSet d` and every strong
  assignment at `(ξ, distExp d ξ)` (through C9's `mobSmallScaleLE_holds`).
* `mobGoodAnnulus_cover` — the "consequently" clause: with `p*` of C10's `coverLemmaRd`, a.s. simultaneously for every
  compact `K ⊆ V`, eventually along the dyadic scales `ε = sharpMesh n`, every point of `K` lies in a half-ball
  `B_{ρ/2}(w)` of a good annulus `G_{w,ρ}` with `ρ = 2^{-k} ∈ [ε², ε]`, `w` on the grid of mesh `ε²/(10d)` and
  `B̄_{4ρ}(w) ⊆ V`.

## Proof

*Measurability.* Recentre by `c = −h_r(z)`. C5's `exists_internal_eq_restrict_addConst` and
`exists_mobMetric_eq_restrict_addConst` give measurable `G₁`, `G₂` with, a.s., `e^{ξc} D_h(·,·; A) = G₁((h + c)|_A)` and
`e^{ξc} E(·,·; A) = G₂((h + c)|_A)` on `A × A`. Both metrics are a.s. continuous on `A × A`, so `m`, `ℓ` and (4.13) can be
read on dense sequences of the two spheres (`sphereDiam_eq_iSup_dense`, `setDistIn_eq_iInf_dense`, `mem_of_dense_pair`),
and the countable form of the event is invariant under multiplying all values by one constant in `(0, ∞)`
(`goodForm_smul`). Hence the event is a.s. the preimage of a measurable set under `(G₁, G₂)` at the dense pairs.

*Probability* ([C]'s proof). With `s = s_r(z) = r^{ξQ} e^{ξ h_r(z)}` and `h^{z,r} = h(z + r·) − h_r(z)` (a normalized
LGF), a.s. `m_{z,r} = s · m₁(h^{z,r})` and `ℓ_{z,r} = s · ℓ₁(h^{z,r})` (C5's `ae_internal_zoom`), where `m₁`, `ℓ₁` are the
unit-scale quantities (`gaM1`, `gaEll1`). For the fixed law `normLGFLaw d`, a.s. `0 < ℓ₁` and `m₁ < ∞`
(`gaEll1_pos`, `gaM1_lt_top`), which gives `M` with `P(m₁ > M ℓ₁) < η` and `c > 0` with `P(ℓ₁ < c) < η`
(`exists_gaM1_bad`, `exists_gaEll1_bad`); C9 with error `δc` on the compact set `∂B_α(0) ∪ ∂B_1(0)` of the unit shell
gives the third bound. With `η = (1 − p)/3`, `P(G_{z,r}) ≥ p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 1. The quantities (4.11) and the event (4.12)–(4.13) -/

/-- `ℓ_{z,r} = D(∂B_{αr}(z), ∂B_r(z); A(z, r))`, `A(z, r) = A_{r/4, 4r}(z)` ([C] (4.11), (4.2)). -/
def gaEll (X : ContMetric d) (α r : ℝ) (z : Rd d) : ℝ≥0∞ :=
  setDistIn X (ann z (r / 4) (4 * r)) (sphere z (α * r)) (sphere z r)

/-- `m_{z,r} = sup_{u,v ∈ ∂B_{αr}(z)} D(u, v; A(z, r))` ([C] (4.11)). -/
def gaM (X : ContMetric d) (α r : ℝ) (z : Rd d) : ℝ≥0∞ :=
  ⨆ u ∈ sphere z (α * r), ⨆ v ∈ sphere z (α * r), X.internal (ann z (r / 4) (4 * r)) u v

/-- the unit-scale `ℓ` (`z = 0`, `r = 1`) -/
def gaEll1 (X : ContMetric d) (α : ℝ) : ℝ≥0∞ :=
  setDistIn X (ann 0 (1 / 4) 4) (sphere 0 α) (sphere 0 1)

/-- the unit-scale `m` (`z = 0`, `r = 1`) -/
def gaM1 (X : ContMetric d) (α : ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ sphere (0 : Rd d) α, ⨆ v ∈ sphere (0 : Rd d) α, X.internal (ann 0 (1 / 4) 4) u v

/-- **The good-annulus event `G_{z,r}`** ([C] Lemma 4.4, (4.12)–(4.13), p. 13): `m_{z,r} ≤ M ℓ_{z,r}` and
`E(u, v; A(z, r)) ≤ D_h(u, v; A(z, r)) + δ ℓ_{z,r}` for `u ∈ ∂B_{αr}(z)`, `v ∈ ∂B_r(z)`, with `E(·,·; A(z, r))` the
transported metric of the shell, `mobMetric D ϕ (A(z, r)) h̄ f`. -/
def IsMobGoodAnnulus (D : DistRd d → ContMetric d) (ϕ : Rd d → Rd d) (α M δ r : ℝ) (z : Rd d)
    (h hbar : DistRd d) (f : C(Rd d, ℝ)) : Prop :=
  gaM (D h) α r z ≤ ENNReal.ofReal M * gaEll (D h) α r z ∧
    ∀ u ∈ sphere z (α * r), ∀ v ∈ sphere z r,
      mobMetric D ϕ (ann z (r / 4) (4 * r)) hbar f u v ≤
        (D h).internal (ann z (r / 4) (4 * r)) u v + ENNReal.ofReal δ * gaEll (D h) α r z

/-- **`E(u, v; A(z, r))` in (4.13) is the internal metric of `E = D^ϕ` on the shell** (C5's `internalWith_mobMetric`):
for a shell `A(z, r) ⊆ V` and `u, v ∈ V`, `internalWith (mobMetric D ϕ V h̄ f) A(z, r) u v = mobMetric D ϕ A(z, r) h̄ f u v`,
so `IsMobGoodAnnulus` is exactly [C]'s event (4.12)–(4.13) for `E = mobMetric D ϕ V h̄ f`. -/
theorem internalWith_mobMetric_shell {D : DistRd d → ContMetric d} {ϕ : Rd d → Rd d} {σ : Rd d → ℝ}
    {W V : Set (Rd d)} (hϕ : IsMobNbhd ϕ σ W V) {hbar : DistRd d} {f : C(Rd d, ℝ)} {z : Rd d} {r : ℝ}
    (hAV : ann z (r / 4) (4 * r) ⊆ V) {u v : Rd d} (hu : u ∈ V) (hv : v ∈ V) :
    internalWith (mobMetric D ϕ V hbar f) (ann z (r / 4) (4 * r)) u v =
      mobMetric D ϕ (ann z (r / 4) (4 * r)) hbar f u v :=
  internalWith_mobMetric hϕ hAV (hϕ.subset hu) (hϕ.subset hv)

/-! ## 2. Geometry of shells and spheres -/

theorem sphere_subset_ann (z : Rd d) {r ρ : ℝ} (h1 : r / 4 < ρ) (h2 : ρ < 4 * r) :
    sphere z ρ ⊆ ann z (r / 4) (4 * r) := by
  intro x hx
  have hx' : ‖x - z‖ = ρ := by rw [← dist_eq_norm]; exact hx
  show r / 4 < ‖x - z‖ ∧ ‖x - z‖ < 4 * r
  rw [hx']
  exact ⟨h1, h2⟩

theorem isBounded_ann (z : Rd d) (a b : ℝ) : Bornology.IsBounded (ann z a b) :=
  isBounded_ball.subset fun x hx => by
    rw [mem_ball, dist_eq_norm]
    exact hx.2

/-- `z + r · ∂B_ρ(0) = ∂B_{ρ r}(z)` for `r > 0` -/
theorem image_affine_sphere (z : Rd d) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (fun u : Rd d => z + r • u) '' sphere 0 ρ = sphere z (ρ * r) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : ‖u‖ = ρ := by simpa using hu
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hu', mul_comm]
  · intro hx
    have hx' : ‖x - z‖ = ρ * r := by rw [← dist_eq_norm]; exact hx
    refine ⟨r⁻¹ • (x - z), ?_, zoomAff_inv hr.ne' z x⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hx']
    field_simp

/-- `z + r · A_{1/4,4}(0) = A_{r/4,4r}(z)` for `r > 0` -/
theorem image_affine_ann_of_pos (z : Rd d) {r : ℝ} (hr : 0 < r) :
    (fun u : Rd d => z + r • u) '' ann 0 (1 / 4) 4 = ann z (r / 4) (4 * r) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : 1 / 4 < ‖u‖ ∧ ‖u‖ < 4 := by simpa [ann] using hu
    show r / 4 < ‖z + r • u - z‖ ∧ ‖z + r • u - z‖ < 4 * r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    constructor <;> nlinarith [hu'.1, hu'.2]
  · intro hx
    have hx' : r / 4 < ‖x - z‖ ∧ ‖x - z‖ < 4 * r := hx
    refine ⟨r⁻¹ • (x - z), ?_, zoomAff_inv hr.ne' z x⟩
    show 1 / 4 < ‖r⁻¹ • (x - z) - 0‖ ∧ ‖r⁻¹ • (x - z) - 0‖ < 4
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    constructor
    · rw [lt_inv_mul_iff₀ hr]; linarith [hx'.1]
    · rw [inv_mul_lt_iff₀ hr]; linarith [hx'.2]

/-- `r⁻¹(A_{r/4,4r}(z) − z) = A_{1/4,4}(0)` for `r > 0` -/
theorem zoomSet_ann (z : Rd d) {r : ℝ} (hr : 0 < r) : zoomSet z r (ann z (r / 4) (4 * r)) = ann 0 (1 / 4) 4 := by
  ext u
  rw [mem_zoomSet]
  show r / 4 < ‖z + r • u - z‖ ∧ ‖z + r • u - z‖ < 4 * r ↔ 1 / 4 < ‖u - 0‖ ∧ ‖u - 0‖ < 4
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem rank_Rd_gt_one' (hd : 2 ≤ d) : 1 < Module.rank ℝ (Rd d) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < d by omega)

theorem isConnected_sphere_rd (hd : 2 ≤ d) (z : Rd d) {ρ : ℝ} (hρ : 0 ≤ ρ) : IsConnected (sphere z ρ) :=
  isConnected_sphere (rank_Rd_gt_one' hd) z hρ

/-! ## 3. Dense reduction and scale invariance of the countable form -/

/-- `mem_of_dense_rd` with values in any topological space -/
theorem mem_of_dense_pair {Y : Type*} [TopologicalSpace Y] {F : Rd d × Rd d → Y} {V A B : Set (Rd d)}
    (hF : ContinuousOn F (V ×ˢ V)) {a b : ℕ → Rd d} (ha : ∀ n, a n ∈ V) (hb : ∀ n, b n ∈ V)
    (hA : A ⊆ closure (range a)) (hB : B ⊆ closure (range b)) {Z : Set Y} (hZ : IsClosed Z)
    (hT : ∀ i j, F (a i, b j) ∈ Z) {x y : Rd d} (hx : x ∈ A) (hy : y ∈ B) (hxV : x ∈ V) (hyV : y ∈ V) :
    F (x, y) ∈ Z := by
  have hs : range (Prod.map a b) ⊆ V ×ˢ V := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨ha i, hb j⟩
  have hmem : (x, y) ∈ closure (range (Prod.map a b)) := by
    rw [range_prodMap, closure_prod_eq]
    exact ⟨hA hx, hB hy⟩
  have := ContinuousWithinAt.mem_closure_image ((hF (x, y) ⟨hxV, hyV⟩).mono hs) hmem
  refine closure_minimal ?_ hZ this
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  exact hT i j

/-- the countable form of the event: data `x = (m-values, ℓ-values, E-values)` at the dense pairs -/
def GoodForm (M δ : ℝ) (x : (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞)) : Prop :=
  (⨆ p, x.1 p) ≤ ENNReal.ofReal M * (⨅ p, x.2.1 p) ∧
    ∀ p, x.2.2 p ≤ x.2.1 p + ENNReal.ofReal δ * (⨅ q, x.2.1 q)

theorem measurableSet_goodForm (M δ : ℝ) : MeasurableSet {x | GoodForm M δ x} := by
  have h1 : Measurable fun x : (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) => ⨆ p, x.1 p :=
    Measurable.iSup fun p => (measurable_pi_apply p).comp measurable_fst
  have h2 : Measurable fun x : (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) => ⨅ p, x.2.1 p :=
    Measurable.iInf fun p => (measurable_pi_apply p).comp measurable_snd.fst
  have e : {x | GoodForm M δ x} =
      {x : (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) |
        (⨆ p, x.1 p) ≤ ENNReal.ofReal M * (⨅ p, x.2.1 p)} ∩
      ⋂ p : ℕ × ℕ, {x | x.2.2 p ≤ x.2.1 p + ENNReal.ofReal δ * (⨅ q, x.2.1 q)} := by
    ext x
    simp only [GoodForm, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine (measurableSet_le h1 (h2.const_mul _)).inter (MeasurableSet.iInter fun p => measurableSet_le ?_ ?_)
  · exact (measurable_pi_apply p).comp measurable_snd.snd
  · exact ((measurable_pi_apply p).comp measurable_snd.fst).add (h2.const_mul _)

/-- the countable form is invariant under multiplying all data by one constant `k ∈ (0, ∞)` -/
theorem goodForm_smul {k : ℝ≥0∞} (hk0 : k ≠ 0) (hkt : k ≠ ⊤) (M δ : ℝ) (x y w : ℕ × ℕ → ℝ≥0∞) :
    GoodForm M δ (fun p => k * x p, fun p => k * y p, fun p => k * w p) ↔ GoodForm M δ (x, y, w) := by
  unfold GoodForm
  simp only
  rw [← ENNReal.mul_iSup, ← ENNReal.mul_iInf_of_ne hk0 hkt, mul_left_comm,
    ENNReal.mul_le_mul_iff_right hk0 hkt]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [mul_left_comm (ENNReal.ofReal δ) k, ← mul_add, ENNReal.mul_le_mul_iff_right hk0 hkt]

/-! ## 4. Measurability ([C] Lemma 4.4, last paragraph of the proof) -/

section Meas

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d} {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h hbar : Ω → DistRd d}
  {f : Ω → C(Rd d, ℝ)}

/-- **The good-annulus event is measurable with respect to (4.4)** ([C] Lemma 4.4: "Locality shows that the event is
determined by the field in the open shell. Both inequalities are unchanged by adding a constant to the field"): for a
coupling `(h, h̄, f)` of `ϕ` on `V` and a shell `A(z, r) ⊆ V`, the event `G_{z,r}` is a.s. equal to an event of
`fieldSigma0 h (A(z, r))` (the field on the shell modulo constants). Any `Q`, any `α ∈ (1/4, 4)`, any `M`, `δ`. -/
theorem aeEventIn_mobGoodAnnulus (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (hh : IsWholeSpaceLGF h P) (hhb : IsWholeSpaceLGF hbar P) (hf : Measurable f)
    (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) {α : ℝ} (hα : 1 / 4 < α) (hα4 : α < 4)
    (M δ : ℝ) {z : Rd d} {r : ℝ} (hr : 0 < r) (hAV : ann z (r / 4) (4 * r) ⊆ V) :
    AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r)))
      {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} := by
  apply aeEventIn_of_recentredShell hd hh z hr
  set A : TopologicalSpace.Opens (Rd d) := shellOpen z (r / 4) (4 * r) with hAdef
  have hAe : (A : Set (Rd d)) = ann z (r / 4) (4 * r) := by rw [ann_eq_ball_diff]; rfl
  have hAo : IsOpen (ann z (r / 4) (4 * r)) := isOpen_ann z _ _
  set c : Ω → ℝ := fun ω => -sphereAvg (h ω) r z with hcdef
  have hcm : Measurable c := ((measurable_sphereAvg_left r z).comp hh.measurable).neg
  obtain ⟨G₁, hG₁, hG₁ae⟩ := exists_internal_eq_restrict_addConst hD A hh.isLGFPlusCont hcm
  obtain ⟨G₂, hG₂, hG₂ae⟩ :=
    exists_mobMetric_eq_restrict_addConst hD hϕ A (hAe ▸ hAV) hhb.isLGFPlusCont hf hc hcm
  -- dense sequences of the two spheres
  have hS₁ : sphere z (α * r) ⊆ ann z (r / 4) (4 * r) :=
    sphere_subset_ann z (by nlinarith) (by nlinarith)
  have hS₂ : sphere z r ⊆ ann z (r / 4) (4 * r) := sphere_subset_ann z (by linarith) (by linarith)
  obtain ⟨a, haS, had⟩ := exists_denseSeq_rd (isConnected_sphere_rd hd z (by positivity : 0 ≤ α * r)).nonempty
  obtain ⟨b, hbS, hbd⟩ := exists_denseSeq_rd (isConnected_sphere_rd hd z hr.le).nonempty
  -- the data map on `𝒟'(A)`
  let R : DistOn A → (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) := fun y =>
    (fun p => G₁ y (a p.1) (a p.2), fun p => G₁ y (a p.1) (b p.2), fun p => G₂ y (a p.1) (b p.2))
  have hR : Measurable R := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun p => ?_)
      (Measurable.prodMk (measurable_pi_iff.2 fun p => ?_) (measurable_pi_iff.2 fun p => ?_))
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hG₁)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hG₁)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hG₂)
  refine ⟨(fun ω => R (restrictTo A (addConst (h ω) (c ω)))) ⁻¹' {x | GoodForm M δ x}, ?_, ?_⟩
  · exact (hR.comp (Measurable.of_comap_le le_rfl)) (measurableSet_goodForm M δ)
  filter_upwards [hG₁ae, hG₂ae, hD.length P h hh.isLGFPlusCont,
    ae_isLength_addFun hD hhb.isLGFPlusCont hf] with ω h1 h2 hl hl'
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ξ * c ω)) with hkdef
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hAe] at h1 h2
  have hmem : ∀ x, x ∈ ann z (r / 4) (4 * r) → x ∈ A := fun x hx => by
    rw [← SetLike.mem_coe, hAe]; exact hx
  -- the data are `k` times the values of the two metrics at the dense pairs
  have hRe : R (restrictTo A (addConst (h ω) (c ω))) =
      (fun p => k * (D (h ω)).internal (ann z (r / 4) (4 * r)) (a p.1) (a p.2),
        fun p => k * (D (h ω)).internal (ann z (r / 4) (4 * r)) (a p.1) (b p.2),
        fun p => k * mobMetric D ϕ (ann z (r / 4) (4 * r)) (hbar ω) (f ω) (a p.1) (b p.2)) := by
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · exact (h1 _ (hmem _ (hS₁ (haS p.1))) _ (hmem _ (hS₁ (haS p.2)))).symm
    · exact (h1 _ (hmem _ (hS₁ (haS p.1))) _ (hmem _ (hS₂ (hbS p.2)))).symm
    · exact (h2 _ (hmem _ (hS₁ (haS p.1))) _ (hmem _ (hS₂ (hbS p.2)))).symm
  show IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω) =
    GoodForm M δ (R (restrictTo A (addConst (h ω) (c ω))))
  rw [hRe, goodForm_smul hk0 hkt]
  -- the dense reduction
  have eM : gaM (D (h ω)) α r z = ⨆ p : ℕ × ℕ, (D (h ω)).internal (ann z (r / 4) (4 * r)) (a p.1) (a p.2) :=
    sphereDiam_eq_iSup_dense (D (h ω)) hl hAo hS₁ haS had
  have eL : gaEll (D (h ω)) α r z = ⨅ p : ℕ × ℕ, (D (h ω)).internal (ann z (r / 4) (4 * r)) (a p.1) (b p.2) :=
    setDistIn_eq_iInf_dense (D (h ω)) hl hAo hS₁ hS₂ haS hbS had hbd
  unfold IsMobGoodAnnulus GoodForm
  simp only
  rw [← eM, ← eL]
  refine propext (and_congr Iff.rfl ⟨fun H p => H _ (haS p.1) _ (hbS p.2), fun H u hu v hv => ?_⟩)
  have hcont : ContinuousOn (fun q : Rd d × Rd d =>
      (mobMetric D ϕ (ann z (r / 4) (4 * r)) (hbar ω) (f ω) q.1 q.2,
        (D (h ω)).internal (ann z (r / 4) (4 * r)) q.1 q.2 + ENNReal.ofReal δ * gaEll (D (h ω)) α r z))
      (ann z (r / 4) (4 * r) ×ˢ ann z (r / 4) (4 * r)) :=
    (continuousOn_mobMetric (hϕ.mono hAo hAV) hl').prodMk
      (((D (h ω)).continuousOn_internal hl hAo).add continuousOn_const)
  exact mem_of_dense_pair (Z := {q : ℝ≥0∞ × ℝ≥0∞ | q.1 ≤ q.2}) hcont (fun n => hS₁ (haS n))
    (fun n => hS₂ (hbS n)) had hbd (isClosed_le continuous_fst continuous_snd) (fun i j => H (i, j)) hu hv
    (hS₁ hu) (hS₂ hv)

end Meas

/-! ## 5. Unit-scale quantities: positivity, finiteness, and the fixed law -/

section Fixed

theorem sphere_subset_unitAnn {ρ : ℝ} (h1 : 1 / 4 < ρ) (h2 : ρ < 4) : sphere (0 : Rd d) ρ ⊆ ann 0 (1 / 4) 4 := by
  intro x hx
  have hx' : ‖x - 0‖ = ρ := by rw [← dist_eq_norm]; exact hx
  show 1 / 4 < ‖x - 0‖ ∧ ‖x - 0‖ < 4
  rw [hx']
  exact ⟨h1, h2⟩

/-- `ℓ₁ > 0` for every continuous metric (the two spheres are disjoint compact sets) -/
theorem gaEll1_pos (hd : 2 ≤ d) (X : ContMetric d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 < gaEll1 X α := by
  have hSc : IsCompact (sphere (0 : Rd d) α ×ˢ sphere (0 : Rd d) 1) :=
    (isCompact_sphere 0 α).prod (isCompact_sphere 0 1)
  have hSn : (sphere (0 : Rd d) α ×ˢ sphere (0 : Rd d) 1).Nonempty :=
    (isConnected_sphere_rd hd 0 hα0).nonempty.prod (isConnected_sphere_rd hd 0 zero_le_one).nonempty
  obtain ⟨q, hq, hmin⟩ := hSc.exists_isMinOn hSn X.continuous_apply.continuousOn
  have hne : q.1 ≠ q.2 := by
    intro heq
    have h1 : ‖q.1‖ = α := by simpa using hq.1
    have h2 : ‖q.2‖ = 1 := by simpa using hq.2
    rw [heq] at h1
    linarith
  have hpos : 0 < X.1 (q.1, q.2) := X.apply_pos hne
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos) ?_
  unfold gaEll1 setDistIn
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  have hm : X.1 q ≤ X.1 (u, v) := isMinOn_iff.1 hmin (u, v) ⟨hu, hv⟩
  exact (ENNReal.ofReal_le_ofReal hm).trans (X.ofReal_le_internal _ u v)

/-- `m₁ < ∞` for a length metric (the sphere is connected and compact in the shell, `d ≥ 2`) -/
theorem gaM1_lt_top (hd : 2 ≤ d) (X : ContMetric d) (hX : X.IsLength) {α : ℝ} (hα : 1 / 4 < α) (hα4 : α < 4) :
    gaM1 X α < ⊤ := by
  have hAo : IsOpen (ann (0 : Rd d) (1 / 4) 4) := isOpen_ann 0 _ _
  have hSA : sphere (0 : Rd d) α ⊆ ann 0 (1 / 4) 4 := sphere_subset_unitAnn hα hα4
  have hcon := isConnected_sphere_rd hd (0 : Rd d) (by linarith : (0 : ℝ) ≤ α)
  have hSc : IsCompact (sphere (0 : Rd d) α ×ˢ sphere (0 : Rd d) α) :=
    (isCompact_sphere 0 α).prod (isCompact_sphere 0 α)
  have hSn : (sphere (0 : Rd d) α ×ˢ sphere (0 : Rd d) α).Nonempty := hcon.nonempty.prod hcon.nonempty
  have hcont : ContinuousOn (fun q : Rd d × Rd d => X.internal (ann 0 (1 / 4) 4) q.1 q.2)
      (sphere (0 : Rd d) α ×ˢ sphere (0 : Rd d) α) :=
    (X.continuousOn_internal hX hAo).mono (prod_mono hSA hSA)
  obtain ⟨q, hq, hmax⟩ := hSc.exists_isMaxOn hSn hcont
  have hfin : X.internal (ann 0 (1 / 4) 4) q.1 q.2 < ⊤ :=
    lt_top_of_mem_connectedComponentIn hAo (X.continuousOn_internal hX hAo) (fun _ hz => X.internal_self hz)
      (X.internal_comm _) (X.internal_triangle _) (hSA hq.1)
      (hcon.isPreconnected.subset_connectedComponentIn hq.1 hSA hq.2)
  refine lt_of_le_of_lt ?_ hfin
  unfold gaM1
  exact iSup₂_le fun u hu => iSup₂_le fun v hv => isMaxOn_iff.1 hmax (u, v) ⟨hu, hv⟩

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}

theorem measurable_chainInf_of_strong (hD : IsStrongExpMetric d ξ Q D) (U : Set (Rd d)) (u v : Rd d) :
    Measurable fun x : DistRd d => (D x).chainInf U u v :=
  (ContMetric.measurable_chainInf U).comp
    (hD.measurable.prodMk (measurable_const : Measurable fun _ : DistRd d => ((u, v) : Rd d × Rd d)))

/-- measurable versions of `m₁`, `ℓ₁` on dense sequences, equal to them for length metrics -/
theorem exists_measurable_gaM1_gaEll1 (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) {α : ℝ} (hα : 1 / 4 < α)
    (hα1 : α < 1) :
    ∃ mm ll : DistRd d → ℝ≥0∞, Measurable mm ∧ Measurable ll ∧
      ∀ x, (D x).IsLength → gaM1 (D x) α = mm x ∧ gaEll1 (D x) α = ll x := by
  have hAo : IsOpen (ann (0 : Rd d) (1 / 4) 4) := isOpen_ann 0 _ _
  have hSA : sphere (0 : Rd d) α ⊆ ann 0 (1 / 4) 4 := sphere_subset_unitAnn hα (by linarith)
  have hS1A : sphere (0 : Rd d) 1 ⊆ ann 0 (1 / 4) 4 := sphere_subset_unitAnn (by norm_num) (by norm_num)
  obtain ⟨a, haS, had⟩ :=
    exists_denseSeq_rd (isConnected_sphere_rd hd (0 : Rd d) (by linarith : (0 : ℝ) ≤ α)).nonempty
  obtain ⟨b, hbS, hbd⟩ := exists_denseSeq_rd (isConnected_sphere_rd hd (0 : Rd d) zero_le_one).nonempty
  refine ⟨fun x => ⨆ p : ℕ × ℕ, (D x).chainInf (ann 0 (1 / 4) 4) (a p.1) (a p.2),
    fun x => ⨅ p : ℕ × ℕ, (D x).chainInf (ann 0 (1 / 4) 4) (a p.1) (b p.2),
    Measurable.iSup fun p => measurable_chainInf_of_strong hD _ _ _,
    Measurable.iInf fun p => measurable_chainInf_of_strong hD _ _ _, fun x hx => ⟨?_, ?_⟩⟩
  · rw [gaM1, sphereDiam_eq_iSup_dense (D x) hx hAo hSA haS had]
    exact iSup_congr fun p => ContMetric.internal_eq_chainInf _ hx hAo _ _
  · rw [gaEll1, setDistIn_eq_iInf_dense (D x) hx hAo hSA hS1A haS hbS had hbd]
    exact iInf_congr fun p => ContMetric.internal_eq_chainInf _ hx hAo _ _

/-- **The choice of `M`** ([C]: "Choose `M` so that (4.12) fails with probability less than `(1 − p*)/3`. This choice uses
only the fixed law of `m_{z,r}/ℓ_{z,r}`, not `δ`"): for the pinned law `normLGFLaw d`. -/
theorem exists_gaM1_bad (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) {α : ℝ} (hα : 1 / 4 < α) (hα1 : α < 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ normLGFLaw d {x | ¬ gaM1 (D x) α ≤ ENNReal.ofReal M * gaEll1 (D x) α} < η := by
  have := l9b_normLGFLaw_prob hd
  obtain ⟨mm, ll, hmm, hll, hEq⟩ := exists_measurable_gaM1_gaEll1 hd hD hα hα1
  have hlen : ∀ᵐ x ∂(normLGFLaw d), (D x).IsLength :=
    hD.length (normLGFLaw d) id (l9b_normLGFLaw_normalized hd).1.isLGFPlusCont
  set B : ℕ → Set (DistRd d) := fun m => {x | ¬ mm x ≤ (m : ℝ≥0∞) * ll x} with hBdef
  have hBm : ∀ m, MeasurableSet (B m) := fun m => (measurableSet_le hmm (hll.const_mul _)).compl
  have hanti : Antitone B := by
    intro m m' hmm' x hx hle
    refine hx (hle.trans ?_)
    gcongr
  have hnull : normLGFLaw d (⋂ m, B m) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hlen)
    show ¬ (D x).IsLength
    intro hxl
    obtain ⟨eM, eL⟩ := hEq x hxl
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (gaEll1_pos hd (D x) (by linarith) hα1).ne'
      (gaM1_lt_top hd (D x) hxl hα (by linarith)).ne
    exact mem_iInter.1 hx n (by rw [← eM, ← eL]; exact hn.le)
  obtain ⟨m, hm⟩ := exists_measure_lt_of_antitone (normLGFLaw d) hBm hanti hnull hη
  refine ⟨m + 1, by positivity, lt_of_le_of_lt (measure_mono_ae ?_) hm⟩
  filter_upwards [hlen] with x hxl hbad
  obtain ⟨eM, eL⟩ := hEq x hxl
  intro hle
  apply hbad
  rw [eM, eL]
  refine hle.trans ?_
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The choice of `c`** ([C]: "choose `c > 0` so that `ℓ_{z,r} ≥ c s_r(z)` except with probability less than
`(1 − p*)/3`"): for the pinned law `normLGFLaw d`. -/
theorem exists_gaEll1_bad (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) {α : ℝ} (hα : 1 / 4 < α) (hα1 : α < 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ normLGFLaw d {x | gaEll1 (D x) α < ENNReal.ofReal c} < η := by
  have := l9b_normLGFLaw_prob hd
  obtain ⟨mm, ll, hmm, hll, hEq⟩ := exists_measurable_gaM1_gaEll1 hd hD hα hα1
  have hlen : ∀ᵐ x ∂(normLGFLaw d), (D x).IsLength :=
    hD.length (normLGFLaw d) id (l9b_normLGFLaw_normalized hd).1.isLGFPlusCont
  set C : ℕ → Set (DistRd d) := fun m => {x | ll x < ENNReal.ofReal (1 / ((m : ℝ) + 1))} with hCdef
  have hCm : ∀ m, MeasurableSet (C m) := fun m => measurableSet_lt hll measurable_const
  have hanti : Antitone C := by
    intro m m' hmm' x hx
    refine lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal ?_)
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hnull : normLGFLaw d (⋂ m, C m) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hlen)
    show ¬ (D x).IsLength
    intro hxl
    obtain ⟨-, eL⟩ := hEq x hxl
    obtain ⟨t, -, ht0, htl⟩ := ENNReal.lt_iff_exists_real_btwn.1 (gaEll1_pos hd (D x) (by linarith) hα1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.1 ht0)
    have hxn : ll x < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := mem_iInter.1 hx n
    rw [← eL] at hxn
    exact lt_irrefl _ ((hxn.trans_le (ENNReal.ofReal_le_ofReal hn.le)).trans htl)
  obtain ⟨m, hm⟩ := exists_measure_lt_of_antitone (normLGFLaw d) hCm hanti hnull hη
  refine ⟨1 / ((m : ℝ) + 1), by positivity, lt_of_le_of_lt (measure_mono_ae ?_) hm⟩
  filter_upwards [hlen] with x hxl hbad
  obtain ⟨-, eL⟩ := hEq x hxl
  show ll x < _
  rw [← eL]
  exact hbad

end Fixed

/-! ## 6. Scaling of `m`, `ℓ` to the unit shell -/

section Scale

theorem gaM_eq_of_scale {X Y : ContMetric d} {α r : ℝ} (hr : 0 < r) {z : Rd d} {k : ℝ≥0∞}
    (hXY : ∀ u v : Rd d, X.internal (ann z (r / 4) (4 * r)) (z + r • u) (z + r • v) =
      k * Y.internal (ann 0 (1 / 4) 4) u v) :
    gaM X α r z = k * gaM1 Y α := by
  unfold gaM gaM1
  rw [← image_affine_sphere z hr α]
  simp only [iSup_image, hXY, ENNReal.mul_iSup]

theorem gaEll_eq_of_scale {X Y : ContMetric d} {α r : ℝ} (hr : 0 < r) {z : Rd d} {k : ℝ≥0∞} (hk0 : k ≠ 0)
    (hkt : k ≠ ⊤)
    (hXY : ∀ u v : Rd d, X.internal (ann z (r / 4) (4 * r)) (z + r • u) (z + r • v) =
      k * Y.internal (ann 0 (1 / 4) 4) u v) :
    gaEll X α r z = k * gaEll1 Y α := by
  unfold gaEll gaEll1 setDistIn
  have e1 : sphere z r = (fun u : Rd d => z + r • u) '' sphere 0 1 := by rw [image_affine_sphere z hr 1, one_mul]
  rw [← image_affine_sphere z hr α, e1]
  simp only [iInf_image, hXY, ENNReal.mul_iInf_of_ne hk0 hkt]

theorem eq_ofReal_mul_of_eq {s : ℝ} (hs : 0 < s) {X Y : ℝ≥0∞} (h : Y = ENNReal.ofReal s⁻¹ * X) :
    X = ENNReal.ofReal s * Y := by
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

end Scale

/-! ## 7. The probability bound ([C] Lemma 4.4) -/

section Prob

/-- **[C] Lemma 4.4 from the one-sided small-scale comparison** (any `Q`): for every `p < 1` there is a deterministic
`M > 0` (independent of `δ`, of the map and of the coupling) such that for every `δ > 0`, every map of the class
`IsMobNbhd ϕ σ W V` and every compact set of centres `K₀ ⊆ V` there is `r₀ > 0` with: for every coupling `(h, h̄, f)` of
`ϕ` on `V` (any probability space), every `z ∈ K₀` and every `r ∈ (0, r₀]`, the closed shell `A̅(z, r)` lies in `V`, the
good-annulus event `G_{z,r}` is a.s. an event of the field on the shell modulo constants, and `P(G_{z,r}) ≥ p`.
`α ∈ (1/4, 1)` ([C] fixes `α ∈ (1/2, 1)`; only `α < 1` and `∂B_{αr} ⊆ A(z, r)` are used here). -/
theorem mobGoodAnnulus_prob_of_smallScale (hd : 2 ≤ d) {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) {α : ℝ} (hα : 1 / 4 < α) (hα1 : α < 1)
    {p : ℝ} (hp : p < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ K₀ : Set (Rd d), IsCompact K₀ → K₀ ⊆ V → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ z ∈ K₀, ∀ r ∈ Ioc (0 : ℝ) r₀,
        closure (ann z (r / 4) (4 * r)) ⊆ V ∧
        AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r)))
          {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} ∧
        ENNReal.ofReal p ≤ P {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (1 - p) / 3 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; linarith
  have hηE : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  obtain ⟨M, hM, hMb⟩ := exists_gaM1_bad hd hD hα hα1 hηE
  refine ⟨M, hM, ?_⟩
  intro δ hδ ϕ σ W V hϕ K₀ hK₀ hK₀V
  obtain ⟨c, hc0, hcb⟩ := exists_gaEll1_bad hd hD hα hα1 hηE
  have hK₁ : IsCompact (sphere (0 : Rd d) α ∪ sphere (0 : Rd d) 1) :=
    (isCompact_sphere _ _).union (isCompact_sphere _ _)
  have hK₁A : sphere (0 : Rd d) α ∪ sphere (0 : Rd d) 1 ⊆ ann 0 (1 / 4) 4 :=
    union_subset (sphere_subset_unitAnn hα (by linarith)) (sphere_subset_unitAnn (by norm_num) (by norm_num))
  obtain ⟨r₀, hr₀, H⟩ := hS ϕ σ W V hϕ K₀ hK₀ hK₀V (ann 0 (1 / 4) 4) (isOpen_ann 0 _ _) (isBounded_ann 0 _ _)
    _ hK₁ hK₁A (δ * c) (mul_pos hδ hc0) η hη
  refine ⟨r₀, hr₀, ?_⟩
  intro Ω _ P _ h hbar f hh hhb hf hcpl z hz r hr
  obtain ⟨hcl, hbad₃⟩ := H P h hbar f hh hhb hf hcpl z hz r hr
  rw [image_affine_ann_of_pos z hr.1] at hcl hbad₃
  refine ⟨hcl, aeEventIn_mobGoodAnnulus hd hD hϕ hh hhb hf hcpl (by linarith) (by linarith) M δ hr.1
    (subset_closure.trans hcl), ?_⟩
  -- the zoomed field `h^{z,r} = h(z + r·) − h_r(z)` and the normalizer `s = s_r(z)`
  have hcm : Measurable fun ω => -sphereAvg (h ω) r z := ((measurable_sphereAvg_left r z).comp hh.measurable).neg
  obtain ⟨h', hh'def⟩ : ∃ h' : Ω → DistRd d,
      h' = fun ω => addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z) := ⟨_, rfl⟩
  have hh' : IsNormalizedLGF h' P := by
    rw [hh'def]
    exact isNormalizedLGF_zoomField hd hh hr.1 z ((hh.affineComp hr.1 z).addConst hcm)
  obtain ⟨s, hsdef⟩ : ∃ s : Ω → ℝ, s = fun ω => r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z) := ⟨_, rfl⟩
  have hs : ∀ ω, 0 < s ω := fun ω => by
    rw [hsdef]
    exact mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.exp_pos _)
  have hscale : ∀ᵐ ω ∂P, ∀ u v : Rd d,
      (D (h ω)).internal (ann z (r / 4) (4 * r)) (z + r • u) (z + r • v) =
        ENNReal.ofReal (s ω) * (D (h' ω)).internal (ann 0 (1 / 4) 4) u v := by
    filter_upwards [ae_internal_zoom hD hh.isLGFPlusCont hr.1 z] with ω hω u v
    have e := hω (-sphereAvg (h ω) r z) (ann z (r / 4) (4 * r)) u v
    have hinv : r ^ (-(ξ * Q)) * Real.exp (-(ξ * sphereAvg (h ω) r z)) = (s ω)⁻¹ := by
      rw [hsdef]
      dsimp only
      rw [← zoom_factor_inv hr.1 (ξ * Q) (ξ * sphereAvg (h ω) r z), inv_inv]
    rw [zoomSet_ann z hr.1, exp_zoom_factor _ hr.1, hinv] at e
    rw [hh'def]
    exact eq_ofReal_mul_of_eq (hs ω) e
  -- the three bad events
  set B₁ : Set Ω := h' ⁻¹' {x | ¬ gaM1 (D x) α ≤ ENNReal.ofReal M * gaEll1 (D x) α} with hB₁
  set B₂ : Set Ω := h' ⁻¹' {x | gaEll1 (D x) α < ENNReal.ofReal c} with hB₂
  have hP₁ : P B₁ ≤ ENNReal.ofReal η := ((l9b_preimage_le_normLGFLaw hd hh' _).trans_lt hMb).le
  have hP₂ : P B₂ ≤ ENNReal.ofReal η := ((l9b_preimage_le_normLGFLaw hd hh' _).trans_lt hcb).le
  -- off the bad events, the annulus is good
  have hsub : {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)}ᶜ ≤ᵐ[P]
      (B₁ ∪ B₂ ∪ {ω | ¬ ∀ u ∈ sphere (0 : Rd d) α ∪ sphere 0 1, ∀ v ∈ sphere (0 : Rd d) α ∪ sphere 0 1,
          mobMetric D ϕ (ann z (r / 4) (4 * r)) (hbar ω) (f ω) (z + r • u) (z + r • v) ≤
            (D (h ω)).internal (ann z (r / 4) (4 * r)) (z + r • u) (z + r • v) +
              ENNReal.ofReal (δ * c * (r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z)))} : Set Ω) := by
    filter_upwards [hscale] with ω hω hnot
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h1' : gaM1 (D (h' ω)) α ≤ ENNReal.ofReal M * gaEll1 (D (h' ω)) α := not_not.1 h1
    have h2' : ENNReal.ofReal c ≤ gaEll1 (D (h' ω)) α := not_lt.1 h2
    have h3' := not_not.1 h3
    have hk0 : ENNReal.ofReal (s ω) ≠ 0 := (ENNReal.ofReal_pos.2 (hs ω)).ne'
    have eM := gaM_eq_of_scale (α := α) hr.1 hω
    have eL := gaEll_eq_of_scale (α := α) hr.1 hk0 ENNReal.ofReal_ne_top hω
    apply hnot
    refine ⟨?_, ?_⟩
    · rw [eM, eL, mul_left_comm]
      gcongr
    · intro u hu v hv
      obtain ⟨u', hu', rfl⟩ : u ∈ (fun w : Rd d => z + r • w) '' sphere 0 α := by
        rw [image_affine_sphere z hr.1]; exact hu
      obtain ⟨v', hv', rfl⟩ : v ∈ (fun w : Rd d => z + r • w) '' sphere 0 1 := by
        rw [image_affine_sphere z hr.1, one_mul]; exact hv
      refine (h3' u' (Or.inl hu') v' (Or.inr hv')).trans (add_le_add le_rfl ?_)
      have es : r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z) = s ω := by rw [hsdef]
      rw [es, eL]
      calc ENNReal.ofReal (δ * c * s ω) = ENNReal.ofReal δ * (ENNReal.ofReal (s ω) * ENNReal.ofReal c) := by
            rw [← ENNReal.ofReal_mul (hs ω).le, ← ENNReal.ofReal_mul hδ.le]
            congr 1
            ring
        _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal (s ω) * gaEll1 (D (h' ω)) α) := by gcongr
  have hcompl : P {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)}ᶜ ≤ ENNReal.ofReal (1 - p) := by
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add hP₁ hP₂)) hbad₃).trans_eq ?_
    rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by linarith) hη.le, hηdef]
    congr 1
    ring
  have h1 := measure_univ_le_add_compl (μ := P) {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)}
  rw [measure_univ] at h1
  have h2 := h1.trans (add_le_add le_rfl hcompl)
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [ENNReal.ofReal_of_nonpos hp0]
    exact bot_le
  · have e1 : ENNReal.ofReal p = 1 - ENNReal.ofReal (1 - p) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - p)]
      congr 1
      ring
    rw [e1]
    exact tsub_le_iff_right.2 h2

/-- **Packet C13, the named target: [C] Lemma 4.4 (good annuli)** for every `d ≥ 2`, every `ξ ∈ subcritSet d` and every
strong assignment `D` at `(ξ, distExp d ξ)`: `mobGoodAnnulus_prob_of_smallScale` with C9's `mobSmallScaleLE_holds`. -/
theorem mobGoodAnnulus_prob (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {α : ℝ} (hα : 1 / 4 < α)
    (hα1 : α < 1) {p : ℝ} (hp : p < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ K₀ : Set (Rd d), IsCompact K₀ → K₀ ⊆ V → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling (distExp d ξ) ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ z ∈ K₀, ∀ r ∈ Ioc (0 : ℝ) r₀,
        closure (ann z (r / 4) (4 * r)) ⊆ V ∧
        AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r)))
          {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} ∧
        ENNReal.ofReal p ≤ P {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} :=
  mobGoodAnnulus_prob_of_smallScale hd hD (mobSmallScaleLE_holds hd hξ hD) hα hα1 hp

/-- the same in the `d ≥ 3` form of the hypotheses (`0 < ξ`, `√(2d) < distExp d ξ`) -/
theorem mobGoodAnnulus_prob_of_three (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {α : ℝ} (hα : 1 / 4 < α)
    (hα1 : α < 1) {p : ℝ} (hp : p < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ K₀ : Set (Rd d), IsCompact K₀ → K₀ ⊆ V → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling (distExp d ξ) ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ z ∈ K₀, ∀ r ∈ Ioc (0 : ℝ) r₀,
        closure (ann z (r / 4) (4 * r)) ⊆ V ∧
        AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r)))
          {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} ∧
        ENNReal.ofReal p ≤ P {ω | IsMobGoodAnnulus D ϕ α M δ r z (h ω) (hbar ω) (f ω)} :=
  mobGoodAnnulus_prob_of_smallScale (by omega) hD (mobSmallScaleLE_holds_of_three hd hξ hgap hD) hα hα1 hp

end Prob

/-! ## 8. The almost-sure coverings by good annuli ([C] Lemma 4.4, "Consequently …"; Lemma 4.1) -/

/-- **Good-annulus coverings** ([C] Lemma 4.4, last sentence, with Lemma 4.1 = C10's `coverLemmaRd`): there is
`M > 0` (independent of `δ`) such that for every `δ > 0`, every map of the class on `V` and every coupling, almost
surely, simultaneously for every compact `K ⊆ V`, eventually along `ε = sharpMesh n = 2^{-(n+1)}`, every `z ∈ K` lies in
`B_{ρ/2}(w)` for a good annulus `G_{w,ρ}` with `w` on the grid of mesh `ε²/(10d)`, `ρ = 2^{-k} ∈ [ε², ε]` and
`B̄_{4ρ}(w) ⊆ V`. Generic `Q`, from `MobSmallScaleLE`. -/
theorem mobGoodAnnulus_cover_of_smallScale (hd : 2 ≤ d) {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) {α : ℝ} (hα : 1 / 4 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → K ⊆ V → ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
        ∃ w ∈ gridPts (sharpMesh n ^ 2 / (10 * d)), ∃ k : ℕ,
          sharpMesh n ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh n ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
          closedBall w (4 * (1 / 2 ^ k)) ⊆ V ∧
          IsMobGoodAnnulus D ϕ α M δ (1 / 2 ^ k) w (h ω) (hbar ω) (f ω) := by
  obtain ⟨p, -, hp1, HC⟩ := coverLemmaRd hd
  obtain ⟨M, hM, HG⟩ := mobGoodAnnulus_prob_of_smallScale hd hD hS hα hα1 hp1
  refine ⟨M, hM, ?_⟩
  intro δ hδ ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hcpl
  refine HC P h hh V hϕ.isOpen_V (fun w ρ => {ω | IsMobGoodAnnulus D ϕ α M δ ρ w (h ω) (hbar ω) (f ω)})
    fun K hK hKV => ?_
  obtain ⟨r₀, hr₀, Hr⟩ := HG δ hδ ϕ σ W V hϕ K hK hKV
  exact ⟨r₀, hr₀, fun z hz r hr =>
    ⟨(Hr P h hbar f hh hhb hf hcpl z hz r hr).2.1, (Hr P h hbar f hh hhb hf hcpl z hz r hr).2.2⟩⟩

/-- **Good-annulus coverings** for every `d ≥ 2`, `ξ ∈ subcritSet d` and every strong assignment at
`(ξ, distExp d ξ)`. -/
theorem mobGoodAnnulus_cover (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {α : ℝ} (hα : 1 / 4 < α)
    (hα1 : α < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ →
    ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling (distExp d ξ) ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → K ⊆ V → ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
        ∃ w ∈ gridPts (sharpMesh n ^ 2 / (10 * d)), ∃ k : ℕ,
          sharpMesh n ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh n ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
          closedBall w (4 * (1 / 2 ^ k)) ⊆ V ∧
          IsMobGoodAnnulus D ϕ α M δ (1 / 2 ^ k) w (h ω) (hbar ω) (f ω) :=
  mobGoodAnnulus_cover_of_smallScale hd hD (mobSmallScaleLE_holds hd hξ hD) hα hα1

end SmallParameterAllDim.Mob
