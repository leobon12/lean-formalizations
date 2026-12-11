import MinkowskiContent.Toll.CubeGeom

/-!
# The local toll: definitions and basic facts (blueprint B §5, setting; packet MB-3)

Source: [MC] §9 (the characteristic `χ_ε`, the local toll, (9.1)–(9.5)); blueprint `blueprint/B.md` §5 ("Setting").

For a parent cube `A = cube a s` (`s > 0`; the paper's `A = [0,1]^d` is `a = 0`, `s = 1`), its `m`-adic children
`A_k = child a s m k = cube (a + (s/m) k) (s/m)` (`k ∈ gen d m 1`, MB-1's `subCorner a s m 1 k`), `U = 3A = tripleCube a s`,
and a continuous metric `D` (for the toll: `D = D_{X+g}`):

* `cntR D V C r = N_r(C; D^V)` as a real number (`toReal` of the `ℕ∞` count; finite for length metrics);
* `coverExcess D V T r = K_r(T; D^V) = N_r(T; D^V) − 1 ∈ [0, ∞]` (antitone in `r`);
* `charac D m a s r = χ_r = V_r(A) − Σ_k V_r(A_k)` (real; `V_r(C) = N_r(C; D^{3C}) − 1`);
* `phiR D m a s r = φ_r = N_r(A; D^U) − 1 − Σ_k k_k(r)`, `k_k(r) = N_r(A_k; D^U) − 1`;
* `ellR D m a s k r = ℓ_r(A_k) = N_r(A_k; D^{3A_k}) − N_r(A_k; D^U)`; identity `charac = phiR − Σ_k ellR` (**(9.2)**);
* `tollA D m a s ε = A_ε = ∫_1^2 |χ_{uε}| du ∈ [0, ∞]` (the paper's `[a₀, b₀] = [1, 2]`);
* `tollU`, `tollJ`, `tollZ` (`U_ε`, `J_ε`, `Z_ε`, with `c = 1/4`), `cubeCross` (`Z_C = D^{3C}(∂(2C), ∂((5/2)C))`),
  `capB` (`B_C = N_{Z_C/4}(∂(2C); D^{3C})`), `tollB = 1 + Σ_k B_{A_k}`, and the event `tollBad` (`𝔅_{ε,η}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (ContMetric diamIn setDistIn)
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (gen mem_gen subCorner skeleton isCompact_cube isOpen_tripleCube cube_subset_tripleCube
  cubeExcess cubeDiam)

variable {d : ℕ}

/-! ## Counts -/

/-- `N_r(C; D^V)` as a real number. -/
def cntR (D : ContMetric d) (V C : Set (Rd d)) (r : ℝ) : ℝ := ((internalCoverNum D V r C : ℕ∞) : ℝ≥0∞).toReal

/-- `K_r(T; D^V) = N_r(T; D^V) − 1 ∈ [0, ∞]`. -/
def coverExcess (D : ContMetric d) (V T : Set (Rd d)) (r : ℝ) : ℝ≥0∞ := (internalCoverNum D V r T : ℝ≥0∞) - 1

/-- The `k`-th `m`-adic child of `cube a s`. -/
def child (a : Fin d → ℝ) (s : ℝ) (m : ℕ) (k : Fin d → ℕ) : Set (Rd d) := cube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)

/-- The open triple of the `k`-th child. -/
def childTriple (a : Fin d → ℝ) (s : ℝ) (m : ℕ) (k : Fin d → ℕ) : Set (Rd d) :=
  tripleCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)

theorem coverExcess_anti (D : ContMetric d) (V T : Set (Rd d)) : Antitone (coverExcess D V T) :=
  fun _ _ h => tsub_le_tsub_right (ENat.toENNReal_le.2 (MinkowskiContent.Coarse.internalCoverNum_anti_radius D V T h)) 1

theorem coverExcess_comp_mul_anti (D : ContMetric d) (V T : Set (Rd d)) {ε : ℝ} (hε : 0 ≤ ε) :
    Antitone fun u : ℝ => coverExcess D V T (u * ε) :=
  fun _ _ h => coverExcess_anti D V T (mul_le_mul_of_nonneg_right h hε)

theorem internalCoverNum_comp_mul_anti (D : ContMetric d) (V T : Set (Rd d)) {ε : ℝ} (hε : 0 ≤ ε) :
    Antitone fun u : ℝ => (internalCoverNum D V (u * ε) T : ℝ≥0∞) :=
  fun _ _ h => ENat.toENNReal_le.2
    (MinkowskiContent.Coarse.internalCoverNum_anti_radius D V T (mul_le_mul_of_nonneg_right h hε))

theorem measurable_cntR_comp_mul (D : ContMetric d) (V T : Set (Rd d)) {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable fun u : ℝ => cntR D V T (u * ε) :=
  ENNReal.measurable_toReal.comp (internalCoverNum_comp_mul_anti D V T hε).measurable

/-- Finiteness for length metrics (MA-2's `internalCoverNum_lt_top`). -/
theorem internalCoverNum_ne_top {D : ContMetric d} (hD : D.IsLength) {V C : Set (Rd d)} (hV : IsOpen V)
    (hC : IsCompact C) (hCV : C ⊆ V) {r : ℝ} (hr : 0 < r) : internalCoverNum D V r C ≠ ⊤ :=
  (MinkowskiContent.Coarse.internalCoverNum_lt_top hD hV hC hCV hr).ne

theorem one_le_internalCoverNum_of_nonempty (D : ContMetric d) {V C : Set (Rd d)} (hC : C.Nonempty) (r : ℝ) :
    1 ≤ internalCoverNum D V r C := by
  obtain ⟨x, hx⟩ := hC
  refine le_iInf₂ fun S _ => le_iInf fun hS => ?_
  obtain ⟨c, hc, -⟩ := hS x hx
  exact Set.one_le_encard_iff_nonempty.2 ⟨c, hc⟩

theorem ofReal_cntR {D : ContMetric d} {V C : Set (Rd d)} {r : ℝ} (h : internalCoverNum D V r C ≠ ⊤) :
    ENNReal.ofReal (cntR D V C r) = internalCoverNum D V r C :=
  ENNReal.ofReal_toReal (by simpa using h)

theorem ofReal_cntR_sub_one {D : ContMetric d} {V C : Set (Rd d)} {r : ℝ} (h : internalCoverNum D V r C ≠ ⊤) :
    ENNReal.ofReal (cntR D V C r - 1) = coverExcess D V C r := by
  rw [ENNReal.ofReal_sub _ zero_le_one, ofReal_cntR h, ENNReal.ofReal_one, coverExcess]

theorem cntR_nonneg (D : ContMetric d) (V C : Set (Rd d)) (r : ℝ) : 0 ≤ cntR D V C r := ENNReal.toReal_nonneg

theorem one_le_cntR {D : ContMetric d} {V C : Set (Rd d)} {r : ℝ} (h : internalCoverNum D V r C ≠ ⊤)
    (hC : C.Nonempty) : 1 ≤ cntR D V C r := by
  have h1 : (1 : ℝ≥0∞) ≤ (internalCoverNum D V r C : ℝ≥0∞) := by
    rw [← ENat.toENNReal_one]; exact ENat.toENNReal_le.2 (one_le_internalCoverNum_of_nonempty D hC r)
  have := ENNReal.toReal_mono (by simpa using h) h1
  simpa [cntR] using this

/-- Order of real counts from order of `ℕ∞` counts (the larger one finite). -/
theorem cntR_le_of_le {D₁ D₂ : ContMetric d} {V₁ V₂ C₁ C₂ : Set (Rd d)} {r₁ r₂ : ℝ}
    (h : internalCoverNum D₁ V₁ r₁ C₁ ≤ internalCoverNum D₂ V₂ r₂ C₂) (h₂ : internalCoverNum D₂ V₂ r₂ C₂ ≠ ⊤) :
    cntR D₁ V₁ C₁ r₁ ≤ cntR D₂ V₂ C₂ r₂ :=
  ENNReal.toReal_mono (by simpa using h₂) (ENat.toENNReal_le.2 h)

theorem cntR_anti {D : ContMetric d} {V C : Set (Rd d)} {r r' : ℝ} (hrr' : r ≤ r')
    (h : internalCoverNum D V r C ≠ ⊤) : cntR D V C r' ≤ cntR D V C r :=
  cntR_le_of_le (MinkowskiContent.Coarse.internalCoverNum_anti_radius D V C hrr') h

/-! ## The toll -/

/-- The characteristic `χ_r = V_r(A) − Σ_k V_r(A_k)`, `V_r(C) = N_r(C; D^{3C}) − 1` (real). -/
def charac (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s r : ℝ) : ℝ :=
  (cntR D (tripleCube a s) (cube a s) r - 1) -
    ∑ k ∈ gen d m 1, (cntR D (childTriple a s m k) (child a s m k) r - 1)

/-- `φ_r = N_r(A; D^U) − 1 − Σ_k k_k(r)`, `k_k(r) = N_r(A_k; D^U) − 1`, `U = 3A`. -/
def phiR (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s r : ℝ) : ℝ :=
  (cntR D (tripleCube a s) (cube a s) r - 1) -
    ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) r - 1)

/-- `ℓ_r(A_k) = N_r(A_k; D^{3A_k}) − N_r(A_k; D^U)`. -/
def ellR (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) (k : Fin d → ℕ) (r : ℝ) : ℝ :=
  cntR D (childTriple a s m k) (child a s m k) r - cntR D (tripleCube a s) (child a s m k) r

/-- **(9.2), identity**: `χ_r = φ_r − Σ_k ℓ_r(A_k)`. -/
theorem charac_eq (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s r : ℝ) :
    charac D m a s r = phiR D m a s r - ∑ k ∈ gen d m 1, ellR D m a s k r := by
  simp only [charac, phiR, ellR]
  rw [show ∑ k ∈ gen d m 1, (cntR D (childTriple a s m k) (child a s m k) r - 1) =
      ∑ k ∈ gen d m 1, ((cntR D (tripleCube a s) (child a s m k) r - 1) +
        (cntR D (childTriple a s m k) (child a s m k) r - cntR D (tripleCube a s) (child a s m k) r)) from
      Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_add_distrib]
  ring

/-- The local toll `A_ε = ∫_1^2 |χ_{uε}| du ∈ [0, ∞]`. -/
def tollA (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal |charac D m a s (u * ε)|

/-- `U_ε = V_{ε/4}(A) + Σ_k V_{ε/4}(A_k)` (MB-1's `cubeExcess`). -/
def tollU (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  cubeExcess D (ε / 4) a s + ∑ k ∈ gen d m 1, cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)

/-- `J_ε = Σ_{k ≠ k'} min(V_{ε/4}(A_k), V_{ε/4}(A_{k'}))` (ordered pairs of distinct children). -/
def tollJ (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  ∑ p ∈ (gen d m 1).offDiag, min (cubeExcess D (ε / 4) (subCorner a s m 1 p.1) (s / (m : ℝ) ^ 1))
    (cubeExcess D (ε / 4) (subCorner a s m 1 p.2) (s / (m : ℝ) ^ 1))

/-- `Z_ε = K_{ε/4}(S; D^U) + Σ_k K_{ε/4}(∂(2A_k); D^{3A_k})`, `S` = MB-1's skeleton (`⋃_k ∂A_k`). -/
def tollZ (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  coverExcess D (tripleCube a s) (skeleton m a s) (ε / 4) +
    ∑ k ∈ gen d m 1, coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
      (ε / 4)

/-- The crossing distance `Z_C = D^{3C}(∂(2C), ∂((5/2)C))` of `C = cube a s`. -/
def cubeCross (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) : ℝ≥0∞ :=
  setDistIn D (tripleCube a s) (frontier (dblCube a s)) (frontier (fhCube a s))

/-- The localization cap `B_C = N_{Z_C/4}(∂(2C); D^{3C})` of `C = cube a s`. -/
def capB (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) : ℝ≥0∞ :=
  (internalCoverNum D (tripleCube a s) ((cubeCross D a s).toReal / 4) (frontier (dblCube a s)) : ℝ≥0∞)

/-- `B = 1 + Σ_k B_{A_k}`. -/
def tollB (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) : ℝ≥0∞ :=
  1 + ∑ k ∈ gen d m 1, capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)

/-- The event `𝔅_{ε,η}`: `diam(S; D^U) > ηε`, or two distinct children with `diam(A_k; D^{3A_k}) > ηε`. -/
def tollBad (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε η : ℝ) : Prop :=
  ENNReal.ofReal (η * ε) < diamIn D (tripleCube a s) (skeleton m a s) ∨
    ∃ k ∈ gen d m 1, ∃ k' ∈ gen d m 1, k ≠ k' ∧
      ENNReal.ofReal (η * ε) < cubeDiam D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ∧
      ENNReal.ofReal (η * ε) < cubeDiam D (subCorner a s m 1 k') (s / (m : ℝ) ^ 1)

/-! ## Children: basic facts -/

section Children

variable {a : Fin d → ℝ} {s : ℝ} {m : ℕ}

theorem child_side_pos (hs : 0 < s) (hm : 0 < m) : 0 < s / (m : ℝ) ^ 1 :=
  div_pos hs (pow_pos (Nat.cast_pos.2 hm) 1)

theorem child_subset (hs : 0 < s) {k : Fin d → ℕ} (hk : k ∈ gen d m 1) : child a s m k ⊆ cube a s :=
  MinkowskiContent.Scale.subcube_subset hs.le hk

theorem childTriple_subset (hs : 0 < s) (hm : 0 < m) {k : Fin d → ℕ} (hk : k ∈ gen d m 1) :
    childTriple a s m k ⊆ tripleCube a s :=
  MinkowskiContent.Scale.tripleCube_subcube_subset hs.le hm hk

theorem cube_subset_iUnion_child (hs : 0 < s) (hm : 0 < m) : cube a s ⊆ ⋃ k ∈ gen d m 1, child a s m k :=
  MinkowskiContent.Scale.cube_subset_biUnion_subcube hs hm 1

theorem child_subset_childTriple (hs : 0 < s) (hm : 0 < m) (k : Fin d → ℕ) :
    child a s m k ⊆ childTriple a s m k :=
  cube_subset_tripleCube (child_side_pos hs hm)

theorem child_subset_tripleCube (hs : 0 < s) (hm : 0 < m) {k : Fin d → ℕ} (hk : k ∈ gen d m 1) :
    child a s m k ⊆ tripleCube a s :=
  (child_subset_childTriple hs hm k).trans (childTriple_subset hs hm hk)

theorem isCompact_child (k : Fin d → ℕ) : IsCompact (child a s m k) := isCompact_cube _ _

theorem isOpen_childTriple (k : Fin d → ℕ) : IsOpen (childTriple a s m k) := isOpen_tripleCube _ _

theorem child_nonempty (hs : 0 ≤ s) (k : Fin d → ℕ) : (child a s m k).Nonempty :=
  MinkowskiContent.Scale.cube_nonempty (div_nonneg hs (pow_nonneg (Nat.cast_nonneg m) 1))

theorem skeleton_subset_tripleCube (hs : 0 < s) : skeleton m a s ⊆ tripleCube a s :=
  (MinkowskiContent.Scale.skeleton_subset_cube hs.le).trans (cube_subset_tripleCube hs)

theorem isCompact_skeleton (m : ℕ) (a : Fin d → ℝ) (s : ℝ) : IsCompact (skeleton m a s) :=
  (gen d m 1).isCompact_biUnion fun _ _ => (isCompact_cube _ _).of_isClosed_subset isClosed_frontier
    (isClosed_cube _ _).frontier_subset

/-- All counts of the toll are finite for a length metric and `r > 0`. -/
theorem ne_top_parent {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    internalCoverNum D (tripleCube a s) r (cube a s) ≠ ⊤ :=
  internalCoverNum_ne_top hD (isOpen_tripleCube a s) (isCompact_cube a s) (cube_subset_tripleCube hs) hr

theorem ne_top_childU {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {k : Fin d → ℕ}
    (hk : k ∈ gen d m 1) {r : ℝ} (hr : 0 < r) : internalCoverNum D (tripleCube a s) r (child a s m k) ≠ ⊤ :=
  internalCoverNum_ne_top hD (isOpen_tripleCube a s) (isCompact_child k) (child_subset_tripleCube hs hm hk) hr

theorem ne_top_childIn {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) (k : Fin d → ℕ)
    {r : ℝ} (hr : 0 < r) : internalCoverNum D (childTriple a s m k) r (child a s m k) ≠ ⊤ :=
  internalCoverNum_ne_top hD (isOpen_childTriple k) (isCompact_child k) (child_subset_childTriple hs hm k) hr

/-- `N_r(A_k; D^U) ≤ N_r(A_k; D^{3A_k})` (`3A_k ⊆ U`), so `ℓ_r(A_k) ≥ 0`. -/
theorem internalCoverNum_childU_le (D : ContMetric d) (hs : 0 < s) (hm : 0 < m) {k : Fin d → ℕ}
    (hk : k ∈ gen d m 1) (r : ℝ) :
    internalCoverNum D (tripleCube a s) r (child a s m k) ≤ internalCoverNum D (childTriple a s m k) r (child a s m k) :=
  internalCoverNum_le_of_subset D (childTriple_subset hs hm hk) r _

theorem ellR_nonneg {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {k : Fin d → ℕ}
    (hk : k ∈ gen d m 1) {r : ℝ} (hr : 0 < r) : 0 ≤ ellR D m a s k r :=
  sub_nonneg.2 (cntR_le_of_le (internalCoverNum_childU_le D hs hm hk r) (ne_top_childIn hD hs hm k hr))

end Children

end MinkowskiContent.Toll
