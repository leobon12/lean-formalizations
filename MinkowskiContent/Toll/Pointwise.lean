import MinkowskiContent.Toll.Lemma91

/-!
# Pointwise deterministic toll estimates: (9.2), child nets, one large child (blueprint B §5.2; packet MB-3)

Source: [MC] §9 ((9.2), (9.3), (9.5)); blueprint `blueprint/B.md` §5.2.

For a length metric `D`, the parent `A = cube a s` (`s > 0`), its `m`-adic children `A_k` (`m ≥ 1`), `U = 3A`, `d ≥ 1`
and a radius `r > 0` (notation of `Toll/Defs.lean`; `n = N_r(A; D^U)`, `o_k = N_r(A_k; D^U)`,
`i_k = N_r(A_k; D^{3A_k})`, all finite):

* **(9.2)** `phiR_le`: `φ_r ≤ M − 1` (`M = m^d` children; N3); `neg_phiR_le`: `(φ_r)_− ≤ Σ_{k ≠ k'} min(o_k − 1, o_{k'} − 1)`
  (N1, the largest child);
* **child nets** `neg_phiR_le_net`: `−φ_r ≤ Σ_k [o_k(r) − o_k((1+η)r)] + 1 + M (N_{ηr/4}(S; D^U) − 1)`;
* **cap** `ellR_le_capB`: `ℓ_r(A_k) ≤ B_{A_k}` (Lemma 9.1 (a)); `ellR_le_net`:
  `ℓ_r(A_k) ≤ [i_k(r) − i_k((1+η)r)] + 2 (N_{ηr/4}(∂(2A_k); D^{3A_k}) − 1)` (Lemma 9.1 (c));
* **one large child** `phiR_le_of_one_large`: if `diam(S; D^U) ≤ ηε` and every child but `A_{k₀}` has
  `diam(A_k; D^{3A_k}) ≤ ηε` (`2η < 1`, `u ≥ 1`), then `φ_{uε} ≤ o_{k₀}((1−2η)uε) − o_{k₀}(uε)`.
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

/-! ## Real counts of sums -/

theorem toReal_enat_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) (hf : ∀ i ∈ s, f i ≠ ⊤) :
    (((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞)).toReal = ∑ i ∈ s, ((f i : ℝ≥0∞)).toReal := by
  have h : (((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞)) = ∑ i ∈ s, (f i : ℝ≥0∞) := map_sum ENat.toENNRealRingHom f s
  rw [h, ENNReal.toReal_sum fun i hi => by simpa using hf i hi]

/-- `N ≤ Σ_k N_k` (finite `N_k`) gives the same inequality for the real counts. -/
theorem cntR_le_sum {ι : Type*} {D : ContMetric d} {V C : Set (Rd d)} {r : ℝ} (s : Finset ι)
    (f : ι → ℕ∞) (h : internalCoverNum D V r C ≤ ∑ i ∈ s, f i) (hf : ∀ i ∈ s, f i ≠ ⊤) :
    cntR D V C r ≤ ∑ i ∈ s, ((f i : ℝ≥0∞)).toReal := by
  have hfin : ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) ≠ ⊤ := by
    have : (∑ i ∈ s, f i : ℕ∞) ≠ ⊤ := (ENat.sum_lt_top.2 fun i hi => lt_top_iff_ne_top.2 (hf i hi)).ne
    simpa using this
  rw [← toReal_enat_sum s f hf]
  exact ENNReal.toReal_mono hfin (ENat.toENNReal_le.2 h)

section Parent

variable {a : Fin d → ℝ} {s : ℝ} {m : ℕ}

/-- **(9.2), upper bound**: `φ_r ≤ M − 1` (N3: `N_r(A; D^U) ≤ Σ_k N_r(A_k; D^U)`). -/
theorem phiR_le {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    phiR D m a s r ≤ (gen d m 1).card - 1 := by
  have hcov : internalCoverNum D (tripleCube a s) r (cube a s) ≤
      ∑ k ∈ gen d m 1, internalCoverNum D (tripleCube a s) r (child a s m k) :=
    (MinkowskiContent.Coarse.internalCoverNum_mono_set D _ r (cube_subset_iUnion_child hs hm)).trans
      (MinkowskiContent.Scale.internalCoverNum_biUnion_le D _ r _ _)
  have h := cntR_le_sum (gen d m 1) _ hcov fun k hk => ne_top_childU hD hs hm hk hr
  simp only [phiR, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  change cntR D (tripleCube a s) (cube a s) r ≤ ∑ k ∈ gen d m 1, cntR D (tripleCube a s) (child a s m k) r at h
  linarith

/-- Children counts in `U` are at least `1` and at most the parent count. -/
theorem one_le_cntR_childU {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {k : Fin d → ℕ}
    (hk : k ∈ gen d m 1) {r : ℝ} (hr : 0 < r) : 1 ≤ cntR D (tripleCube a s) (child a s m k) r :=
  one_le_cntR (ne_top_childU hD hs hm hk hr) (child_nonempty hs.le k)

theorem cntR_childU_le {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) {k : Fin d → ℕ} (hk : k ∈ gen d m 1)
    {r : ℝ} (hr : 0 < r) : cntR D (tripleCube a s) (child a s m k) r ≤ cntR D (tripleCube a s) (cube a s) r :=
  cntR_le_of_le (MinkowskiContent.Coarse.internalCoverNum_mono_set D _ r (child_subset hs hk)) (ne_top_parent hD hs hr)

/-- **(9.2), lower bound**: `−φ_r ≤ Σ_{k ≠ k'} min(o_k − 1, o_{k'} − 1)` (ordered pairs of distinct children). -/
theorem neg_phiR_le {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    -phiR D m a s r ≤ ∑ p ∈ (gen d m 1).offDiag,
      min (cntR D (tripleCube a s) (child a s m p.1) r - 1) (cntR D (tripleCube a s) (child a s m p.2) r - 1) := by
  classical
  set o : (Fin d → ℕ) → ℝ := fun k => cntR D (tripleCube a s) (child a s m k) r with ho
  obtain ⟨k₀, hk₀, hmax⟩ := (gen d m 1).exists_max_image o (gen_one_nonempty d hm)
  have hle : o k₀ ≤ cntR D (tripleCube a s) (cube a s) r := cntR_childU_le hD hs hk₀ hr
  have hsplit := Finset.sum_erase_add (gen d m 1) (fun k => o k - 1) hk₀
  have hpairs : ∑ k ∈ (gen d m 1).erase k₀, (o k - 1) ≤
      ∑ p ∈ (gen d m 1).offDiag, min (o p.1 - 1) (o p.2 - 1) := by
    calc ∑ k ∈ (gen d m 1).erase k₀, (o k - 1)
        = ∑ k ∈ (gen d m 1).erase k₀, min (o k₀ - 1) (o k - 1) :=
          Finset.sum_congr rfl fun k hk => (min_eq_right (by linarith [hmax k (Finset.mem_of_mem_erase hk)])).symm
      _ = ∑ p ∈ ((gen d m 1).erase k₀).image (fun k => (k₀, k)), min (o p.1 - 1) (o p.2 - 1) := by
          rw [Finset.sum_image fun x _ y _ h => (Prod.ext_iff.1 h).2]
      _ ≤ ∑ p ∈ (gen d m 1).offDiag, min (o p.1 - 1) (o p.2 - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
          · intro p hp
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
            exact Finset.mem_offDiag.2 ⟨hk₀, Finset.mem_of_mem_erase hk, (Finset.ne_of_mem_erase hk).symm⟩
          · obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hp
            exact le_min (by linarith [one_le_cntR_childU hD hs hm h1 hr (a := a)])
              (by linarith [one_le_cntR_childU hD hs hm h2 hr (a := a)])
  simp only [phiR]
  change -(cntR D (tripleCube a s) (cube a s) r - 1 - ∑ k ∈ gen d m 1, (o k - 1)) ≤ _
  linarith

/-- **Child nets** (blueprint B §5.2, (9.3)): `−φ_r ≤ Σ_k [o_k(r) − o_k((1+η)r)] + 1 + M (N_{ηr/4}(S; D^U) − 1)`. -/
theorem neg_phiR_le_net [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    -phiR D m a s r ≤ ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) r -
        cntR D (tripleCube a s) (child a s m k) ((1 + η) * r)) + 1 +
      (gen d m 1).card * (cntR D (tripleCube a s) (skeleton m a s) (η * r / 4) - 1) := by
  classical
  have hρ : 0 < η * r / 4 := by positivity
  have hnet := sum_internalCoverNum_le_childNet D (U := tripleCube a s) (gen d m 1) (child a s m)
    (fun k _ => isClosed_cube _ _) (fun k hk => child_subset hs hk)
    (fun k hk => frontier_child_subset_skeleton hk)
    (fun k _ k' _ hkk' => disjoint_interior_child hs hm hkk') hr.le hρ
  have hanti : ∀ k ∈ gen d m 1, internalCoverNum D (tripleCube a s) ((1 + η) * r) (child a s m k) ≤
      internalCoverNum D (tripleCube a s) (r + 2 * (η * r / 4)) (child a s m k) := fun k _ =>
    MinkowskiContent.Coarse.internalCoverNum_anti_radius D _ _ (by nlinarith)
  have hfinA := ne_top_parent (a := a) hD hs hr
  have hfinS : internalCoverNum D (tripleCube a s) (η * r / 4) (skeleton m a s) ≠ ⊤ :=
    internalCoverNum_ne_top hD (isOpen_tripleCube a s) (isCompact_skeleton m a s) (skeleton_subset_tripleCube hs) hρ
  have hsum : ∑ k ∈ gen d m 1, cntR D (tripleCube a s) (child a s m k) ((1 + η) * r) ≤
      cntR D (tripleCube a s) (cube a s) r + (gen d m 1).card * cntR D (tripleCube a s) (skeleton m a s) (η * r / 4) := by
    have hle := ENat.toENNReal_le.2 ((Finset.sum_le_sum hanti).trans hnet)
    rw [ENat.toENNReal_add, ENat.toENNReal_mul, ENat.toENNReal_coe] at hle
    have hA' := ENat.toENNReal_ne_top.2 hfinA
    have hS' := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (gen d m 1).card) (ENat.toENNReal_ne_top.2 hfinS)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA', hS'⟩) hle
    rw [toReal_enat_sum (gen d m 1) (fun k => internalCoverNum D (tripleCube a s) ((1 + η) * r) (child a s m k))
      fun k hk => ne_top_childU hD hs hm hk (by nlinarith), ENNReal.toReal_add hA' hS', ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at this
    exact this
  simp only [phiR, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **Cap** (Lemma 9.1 (a)): `ℓ_r(A_k) ≤ B_{A_k}`. -/
theorem ellR_le_capB [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m)
    {k : Fin d → ℕ} (hk : k ∈ gen d m 1) {r : ℝ} (hr : 0 < r) :
    ellR D m a s k r ≤ (capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)).toReal := by
  have ht := child_side_pos hs hm (s := s)
  have h : (internalCoverNum D (childTriple a s m k) r (child a s m k) : ℝ≥0∞) ≤
      internalCoverNum D (tripleCube a s) r (child a s m k) + capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) :=
    lemma91a hD ht (tripleCube a s) r
  have hfinU := ENat.toENNReal_ne_top.2 (ne_top_childU hD hs hm hk hr (a := a))
  have hfinB := capB_ne_top hD ht (b := subCorner a s m 1 k)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinU, hfinB⟩) h
  rw [ENNReal.toReal_add hfinU hfinB] at h2
  have h3 : cntR D (childTriple a s m k) (child a s m k) r ≤
      cntR D (tripleCube a s) (child a s m k) r + (capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)).toReal := h2
  simp only [ellR]
  linarith

/-- **Lemma 9.1 (c) for the toll**: `ℓ_r(A_k) ≤ [i_k(r) − i_k((1+η)r)] + 2 (N_{ηr/4}(∂(2A_k); D^{3A_k}) − 1)`. -/
theorem ellR_le_net [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m)
    {k : Fin d → ℕ} (hk : k ∈ gen d m 1) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ellR D m a s k r ≤ (cntR D (childTriple a s m k) (child a s m k) r -
        cntR D (childTriple a s m k) (child a s m k) ((1 + η) * r)) +
      2 * (cntR D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) (η * r / 4) - 1) := by
  have ht := child_side_pos hs hm (s := s)
  have h : (internalCoverNum D (childTriple a s m k) ((1 + η) * r) (child a s m k) : ℝ≥0∞) ≤
      internalCoverNum D (tripleCube a s) r (child a s m k) +
        2 * coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
          (η * r / 4) :=
    lemma91c D ht (tripleCube a s) hr hη
  have hfinU := ENat.toENNReal_ne_top.2 (ne_top_childU hD hs hm hk hr (a := a))
  have hρ : 0 < η * r / 4 := by positivity
  have hfinS : internalCoverNum D (childTriple a s m k) (η * r / 4)
      (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) ≠ ⊤ :=
    internalCoverNum_ne_top hD (isOpen_childTriple k) (isCompact_frontier_dblCube _ _)
      (frontier_dblCube_subset ht) hρ
  have hS1 : 1 ≤ cntR D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
      (η * r / 4) := one_le_cntR hfinS (frontier_dblCube_nonempty _ ht.le)
  have hK : (coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
      (η * r / 4)).toReal =
      cntR D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) (η * r / 4) - 1 := by
    rw [← ofReal_cntR_sub_one hfinS, ENNReal.toReal_ofReal (by linarith)]
  have hKfin : coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
      (η * r / 4) ≠ ⊤ := by
    rw [← ofReal_cntR_sub_one hfinS]; exact ENNReal.ofReal_ne_top
  have h2K := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hKfin
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinU, h2K⟩) h
  rw [ENNReal.toReal_add hfinU h2K, ENNReal.toReal_mul, hK] at h2
  have h3 : cntR D (childTriple a s m k) (child a s m k) ((1 + η) * r) ≤
      cntR D (tripleCube a s) (child a s m k) r + (2 : ℝ≥0∞).toReal *
        (cntR D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) (η * r / 4) - 1) :=
    h2
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h3
  simp only [ellR]
  linarith

/-- **One large child** ((9.5)): if `diam(S; D^U) ≤ ηε` and every child but `A_{k₀}` has `diam(A_k; D^{3A_k}) ≤ ηε`,
then `φ_{uε} ≤ o_{k₀}((1−2η)uε) − o_{k₀}(uε)` (`ε > 0`, `0 < 2η < 1`, `u ≥ 1`). -/
theorem phiR_le_of_one_large [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m)
    {ε η u : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη2 : 2 * η < 1) (hu : 1 ≤ u)
    (hS : diamIn D (tripleCube a s) (skeleton m a s) ≤ ENNReal.ofReal (η * ε)) {k₀ : Fin d → ℕ}
    (hk₀ : k₀ ∈ gen d m 1)
    (hsmall : ∀ k ∈ gen d m 1, k ≠ k₀ → cubeDiam D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ≤ ENNReal.ofReal (η * ε)) :
    phiR D m a s (u * ε) ≤ cntR D (tripleCube a s) (child a s m k₀) ((1 - 2 * η) * u * ε) -
      cntR D (tripleCube a s) (child a s m k₀) (u * ε) := by
  classical
  have hρ : 0 < (1 - 2 * η) * u * ε := by
    have : 0 < 1 - 2 * η := by linarith
    have hu0 : 0 < u := by linarith
    positivity
  have hηε : 0 ≤ η * ε := by positivity
  have hone := internalCoverNum_le_of_one_large D (U := tripleCube a s) (K := cube a s) (S := skeleton m a s)
    (gen d m 1) (child a s m) (childTriple a s m) (cube_subset_iUnion_child hs hm)
    (fun k hk => childTriple_subset hs hm hk) (fun k hk => child_inter_skeleton_nonempty hs.le hk) hk₀ hρ.le
    hηε hηε hsmall hS
  have hrad : (1 - 2 * η) * u * ε + η * ε + η * ε ≤ u * ε := by nlinarith
  have hle : internalCoverNum D (tripleCube a s) (u * ε) (cube a s) ≤
      internalCoverNum D (tripleCube a s) ((1 - 2 * η) * u * ε) (child a s m k₀) :=
    (MinkowskiContent.Coarse.internalCoverNum_anti_radius D _ _ hrad).trans hone
  have huε : 0 < u * ε := by nlinarith
  have hreal := cntR_le_of_le hle (ne_top_childU hD hs hm hk₀ hρ)
  have hsplit := Finset.sum_erase_add (gen d m 1)
    (fun k => cntR D (tripleCube a s) (child a s m k) (u * ε) - 1) hk₀
  have hrest : 0 ≤ ∑ k ∈ (gen d m 1).erase k₀, (cntR D (tripleCube a s) (child a s m k) (u * ε) - 1) :=
    Finset.sum_nonneg fun k hk => by
      linarith [one_le_cntR_childU hD hs hm (Finset.mem_of_mem_erase hk) huε (a := a)]
  simp only [phiR]
  linarith

end Parent

end MinkowskiContent.Toll
