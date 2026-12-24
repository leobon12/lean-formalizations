import StrongConfluence.MshTail

/-!
# The mesh

Level `k`: `r = 2^{-k} = rad k`, sites `site k z = r z`, `z ∈ ℤ^d`.

* `mpt … S k z`: the marked point `a_{k,z}`; `mpt_mem`, `ae_mpt_mem` (`𝒞`), `mpt_local`.
* `ecost … S R k z j w`: cost of the edge from `(k,z)` to `(k+j,w)` in `z + B̄_{Rr}`; `hcost` (`j = 0`), `vcost` (`j = 1`, `w = 2z`, the same point of space). `ecost_eq`: it is `cst` with the relative site `(w - 2^j z)/2^j`.
* `ecost_aemeasurable`, `ecost_finite_local`, `ecost_local`, `ecost_tail`, `law_mesh_dyadic`: the clauses of the mesh.
* The range: `rng j e = |e|/2^j + 1` (Euclidean length), so `1` for `vcost` and `2` for `hcost` of nearest neighbours.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox latPt latPt_apply)
open HigherDimLFPP.Perc (Zd)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Msh

variable {d : ℕ}

/-- the scale `2^{-k}` -/
def rad (k : ℕ) : PosReal := ⟨2⁻¹ ^ k, by positivity⟩

theorem coe_rad (k : ℕ) : (rad k : ℝ) = 2⁻¹ ^ k := rfl
theorem rad_zero : rad 0 = 1 := Subtype.ext (pow_zero _)
theorem rad_add (k j : ℕ) : rad (k + j) = rad k * rad j := Subtype.ext (pow_add _ _ _)
theorem rad_le_one (k : ℕ) : (rad k : ℝ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- the site `z` of level `k`, a point of `2^{-k}ℤ^d` -/
def site (k : ℕ) (z : Zd d) : Space d := latPt (rad k : ℝ) z

/-- the offset of `w` (level `k+j`) from `z` (level `k`), in lattice units of the level `k+j` -/
def off (j : ℕ) (z w : Zd d) : Zd d := fun i => w i - 2 ^ j * z i

/-- the site `w` of level `k+j` in the coordinates `z + 2^{-k}·` -/
theorem site_add (k j : ℕ) (z w : Zd d) : site (k + j) w = site k z + (rad k : ℝ) • site j (off j z w) := by
  ext i
  simp only [site, latPt_apply, off, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coe_rad, pow_add]
  push_cast
  have h : (2⁻¹ : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((2⁻¹ : ℝ) ^ k * z i) * h

theorem off_two (z : Zd d) : off 1 z (fun i => 2 * z i) = 0 := funext fun i => by simp [off]
theorem site_zero (k : ℕ) : site k (0 : Zd d) = 0 := by ext i; simp [site, latPt_apply]

variable [NeZero d] {K : NoiseKernel d} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### The marked points -/

/-- **the marked point `a_{k,z}`** -/
def mpt (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (k : ℕ) (z : Zd d) (ω : Ω) : Space d := pt ξ q ρ D S (site k z) (rad k) ω

/-- `a_{k,z} ∈ z + B̄_{r/10}`, for every `ω` -/
theorem mpt_mem (S : Setup K P) (k : ℕ) (z : Zd d) (ω : Ω) : mpt ξ q ρ D S k z ω ∈ cbox (site k z) (2⁻¹ ^ k / 10) := pt_mem S (site k z) (rad k) ω

/-- a.s. all marked points are in `𝒞` -/
theorem ae_mpt_mem (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) : ∀ᵐ ω ∂P, ∀ (k : ℕ) (z : Zd d), mpt ξ q ρ D S k z ω ∈ finitePoints (nrm ξ ρ D (field S ω)).toExtMetric :=
  ae_all_iff.2 fun k => ae_all_iff.2 fun z => pt_mem_finitePoints hD S (site k z) (rad k)

/-- `a_{k,z}` is a.s. a function of the noise in `{t < r}` near `z + B̄_{r/10}` -/
theorem mpt_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (k : ℕ) (z : Zd d) :
    ∃ G : Ω → Space d, Measurable[noiseBlockSigma P S.W (region c (cbox (site k z) (2⁻¹ ^ k / 10)) (2⁻¹ ^ k))] G ∧ ∀ᵐ ω ∂P, mpt ξ q ρ D S k z ω = G ω := pt_local hd hD hc S (site k z) (rad k)

/-! ### The costs -/

/-- **the cost `𝓛_r^{[z + B̄_{Rr}]}(a_{k,z}, a_{k+j,w})`**, `r = 2^{-k}` -/
def ecost (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d) (ω : Ω) : ℝ≥0∞ :=
  intDist (strip ξ q ρ D S (2⁻¹ ^ k) ω) (cbox (site k z) (R * 2⁻¹ ^ k)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S (k + j) w ω)

/-- the cost of the horizontal edge `(k,z) → (k,z')` -/
def hcost (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (k : ℕ) (z z' : Zd d) (ω : Ω) : ℝ≥0∞ := ecost ξ q ρ D S R k z 0 z' ω

/-- the cost of the vertical edge `(k,z) → (k+1,2z)`, the same point of space -/
def vcost (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (ω : Ω) : ℝ≥0∞ := ecost ξ q ρ D S R k z 1 (fun i => 2 * z i) ω

theorem ecost_eq (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d) : ecost ξ q ρ D S R k z j w = cst ξ q ρ D S R (site k z) (rad k) (site j (off j z w)) (rad j) := by
  funext ω; rw [ecost, cst, mpt, mpt, site_add k j z w, rad_add]; rfl

/-- measurable -/
theorem ecost_aemeasurable (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d) : AEMeasurable (ecost ξ q ρ D S R k z j w) P := by
  rw [ecost_eq]; exact aemeasurable_cst hD S R _ _ _ _

/-- the range of the edges with offset `e` to the level `k+j`, in units of `2^{-k}` -/
def rng (j : ℕ) (e : Zd d) : ℝ := ‖site j e‖ + 1

omit [NeZero d] in
theorem rng_vert (z : Zd d) : rng 1 (off 1 z fun i => 2 * z i) = 1 := by rw [rng, off_two, site_zero, norm_zero, zero_add]

omit [NeZero d] in
theorem rng_le (j : ℕ) (e : Zd d) {n : ℝ} (h : ∀ i, |(e i : ℝ)| ≤ n) (hn : 0 ≤ n) : rng j e ≤ √d * n + 1 := by
  have h1 : site j e ∈ cbox (0 : Space d) n := fun i => by
    simp only [site, latPt_apply, coe_rad, PiLp.zero_apply, sub_zero, abs_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹ ^ j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (rad_le_one j)).trans (h i)
  have h2 := cbox_subset_closedBall 0 hn h1
  rw [mem_closedBall_zero_iff] at h2
  exact add_le_add_left h2 1

/-- **`{c_e < ∞}` is an event of the noise in `{t < r}` near `z + B̄_{Cr}`, `C = rng` independent of `R`.** -/
theorem ecost_finite_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d) :
    ∃ B, MeasurableSet[noiseBlockSigma P S.W (region c (cbox (site k z) (rng j (off j z w) * 2⁻¹ ^ k)) (2⁻¹ ^ k))] B ∧ ∀ᵐ ω ∂P, ecost ξ q ρ D S R k z j w ω < ∞ ↔ ω ∈ B := by
  rw [ecost_eq]; exact cst_finite_local hd hD hc S R _ (rad k) _ _ (rad_le_one j)

/-- **`c_e` is a function of the noise in `{t < r}` near `z + B̄_{max(R,C)r}`.** -/
theorem ecost_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (region c (cbox (site k z) (max R (rng j (off j z w)) * 2⁻¹ ^ k)) (2⁻¹ ^ k))] G ∧ ∀ᵐ ω ∂P, ecost ξ q ρ D S R k z j w ω = G ω := by
  rw [ecost_eq]; exact cst_local hd hD hc S R _ (rad k) _ _ (rad_le_one j)

/-- `{c_e ≤ M}` is an event of the same noise -/
theorem ecost_le_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d) (M : ℝ≥0∞) :
    ∃ B, MeasurableSet[noiseBlockSigma P S.W (region c (cbox (site k z) (max R (rng j (off j z w)) * 2⁻¹ ^ k)) (2⁻¹ ^ k))] B ∧ ∀ᵐ ω ∂P, ecost ξ q ρ D S R k z j w ω ≤ M ↔ ω ∈ B := by
  obtain ⟨G, h1, h2⟩ := ecost_local hd hD hc S R k z j w
  exact ⟨G ⁻¹' Iic M, h1 measurableSet_Iic, h2.mono fun ω h => by rw [h]; rfl⟩

variable (K) in
/-- **The tails, uniformly in `(k,z)`, for finitely many kinds `(j,e)` of edges at once**: `P(c_e = ∞) ≤ ε` for `R ≥ R₀(ε)`; then `P(M < c_e < ∞) ≤ ε` for `M ≥ M₀(R,ε)`. -/
theorem ecost_tail (hD : IsExponentialMetric ξ q ρ D) (T : Finset (ℕ × Zd d)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    (∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d), (j, off j z w) ∈ T → P {ω | ecost ξ q ρ D S R k z j w ω = ∞} ≤ ε) ∧
    ∀ R : ℝ, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (z : Zd d) (j : ℕ) (w : Zd d), (j, off j z w) ∈ T →
      P {ω | ENNReal.ofReal M < ecost ξ q ρ D S R k z j w ω ∧ ecost ξ q ρ D S R k z j w ω < ∞} ≤ ε := by
  constructor
  · obtain ⟨R₀, h⟩ := eventually_atTop.1 ((Filter.eventually_all_finset T).2 fun e _ => tail_top (ρ := ρ) K hD (site e.1 e.2) (rad e.1) hε)
    refine ⟨R₀, fun R hR Ω _ P S k z j w he => ?_⟩
    rw [ecost_eq]; exact h R hR _ he S _ _
  · intro R
    obtain ⟨M₀, h⟩ := eventually_atTop.1 ((Filter.eventually_all_finset T).2 fun e _ => tail_large (ρ := ρ) K hD R (site e.1 e.2) (rad e.1) hε)
    refine ⟨M₀, fun M hM Ω _ P S k z j w he => ?_⟩
    rw [ecost_eq]; exact h M hM _ he S _ _

/-- **The law**: the noise in the coordinates `z + r·`, jointly with the points `(a_{k+j, 2^j z + e} - z)/r` for all `(j,e)` and with countably many codes of the stripped structure in these coordinates, has a law which does not
depend on `(k,z)`, nor on the setup. -/
theorem law_mesh_dyadic (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') {I : Type} [Countable I] {F : I → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {t : I → ℝ} (ht : ∀ i, 0 < t i) (k : ℕ) (z : Zd d) :
    P.map (fun ω => (all (zoom S (site k z) (rad k).2) ω, (fun e : ℕ × Zd d => (2⁻¹ ^ k : ℝ)⁻¹ • (mpt ξ q ρ D S (k + e.1) (fun i => 2 ^ e.1 * z i + e.2 i) ω - site k z)), fun i => code (F i) (affMet 1 (rad k) (site k z) (strip ξ q ρ D S (2⁻¹ ^ k * t i) ω)))) =
      P'.map fun ω => (all S' ω, (fun e : ℕ × Zd d => mpt ξ q ρ D S' e.1 e.2 ω), fun i => code (F i) (strip ξ q ρ D S' (t i) ω)) := by
  have h := law_mesh (fun e : ℕ × Zd d => site e.1 e.2) (fun e => rad e.1) hF ht hD S S' (site k z) (rad k)
  have e1 : ∀ e : ℕ × Zd d, mpt ξ q ρ D S (k + e.1) (fun i => 2 ^ e.1 * z i + e.2 i) = pt ξ q ρ D S (site k z + (rad k : ℝ) • site e.1 e.2) (rad k * rad e.1) := fun e => by
    have h1 : off e.1 z (fun i => 2 ^ e.1 * z i + e.2 i) = e.2 := funext fun i => by simp [off]
    funext ω; rw [mpt, site_add k e.1 z, rad_add, h1]
  simp only [e1]
  exact h

end StrongConfluence.Msh
