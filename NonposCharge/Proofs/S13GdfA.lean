import NonposCharge.Proofs.S13Hme
import NonposCharge.Proofs.S09StaA
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Proposition 13.7 (`prop:goodfields`), first part: deterministic facts

* `exists_poly_near`: the polynomials with rational coefficients are dense in `C(ℝ^d)`, on compact sets.
* `le_mul_of_tendsto`: inequalities between functions pass to limits in `LSC(F)`.
* `limit_mem`: if (13.2) holds for `c_n D_{u_n}` and `D`, and `v_n - u_n → f` locally uniformly, then all limit points of `(c_n D_{v_n}(·,·;F))_F` are in `𝒦(e^{ξf}·D)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Gdf13
open S10Loc S10Lim Glo12 Hme13

variable {d : ℕ}

/-! ### Rational polynomials -/

theorem exists_poly_near (f : C(Space d, ℝ)) {F : Set (Space d)} (hF : IsCompact F) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : MvPolynomial (Fin d) ℚ, ∀ x ∈ F, |f x - polyFun g x| ≤ ε := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  let X : Fin d → C(F, ℝ) := fun i => ⟨fun x => (x : Space d) i, by fun_prop⟩
  let φ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] C(F, ℝ) := MvPolynomial.aeval X
  have hφ : ∀ g x, φ g x = polyFun g (x : Space d) := fun g x => by
    have h := MvPolynomial.map_aeval X (ContinuousMap.evalStarAlgHom ℚ ℝ x : C(F, ℝ) →+* ℝ) g
    rw [polyFun, MvPolynomial.aeval_def]
    refine h.trans ?_
    rw [MvPolynomial.coe_eval₂Hom]
    congr 1
  let A : Subalgebra ℝ C(F, ℝ) :=
    { φ.range.toSubsemiring.topologicalClosure with
      algebraMap_mem' := fun r => by
        change algebraMap ℝ C(F, ℝ) r ∈ closure (φ.range : Set C(F, ℝ))
        have hc : Continuous (algebraMap ℝ C(F, ℝ)) := ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
        refine map_mem_closure hc (Rat.denseRange_cast r) ?_
        rintro _ ⟨q, rfl⟩
        refine ⟨MvPolynomial.C q, ContinuousMap.ext fun x => ?_⟩
        change φ (MvPolynomial.C q) x = (q : ℝ)
        rw [hφ, polyFun, MvPolynomial.aeval_C]; rfl }
  have hA : (A : Set C(F, ℝ)) = closure (φ.range : Set C(F, ℝ)) := rfl
  have hsep : A.SeparatesPoints := fun x y hxy => by
    obtain ⟨i, hi⟩ : ∃ i, (x : Space d) i ≠ (y : Space d) i := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (PiLp.ext h))
    refine ⟨X i, ⟨X i, ?_, rfl⟩, hi⟩
    rw [hA]
    exact subset_closure ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : f.restrict F ∈ closure (φ.range : Set C(F, ℝ)) := by
    have h : f.restrict F ∈ A.topologicalClosure := htop ▸ Algebra.mem_top
    have h' : f.restrict F ∈ closure (A : Set C(F, ℝ)) := h
    rwa [hA, closure_closure] at h'
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hmem ε hε
  refine ⟨g, fun x hx => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := f.restrict F) (g := φ g) ⟨x, hx⟩).trans hg.le
  have e : φ g ⟨x, hx⟩ = polyFun g x := hφ g ⟨x, hx⟩
  change dist (f.restrict F ⟨x, hx⟩) (φ g ⟨x, hx⟩) ≤ ε at h
  rw [e] at h
  exact h

/-! ### Inequalities and limits -/

theorem le_mul_of_tendsto {F : Closeds (Space d)} {x y : ℕ → LSCOn F} {x₀ y₀ : LSCOn F} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    {C : ℝ} (h : ∀ᶠ n in atTop, ∀ p, x n p ≤ ENNReal.ofReal C * y n p) (p : F × F) : x₀ p ≤ ENNReal.ofReal C * y₀ p := by
  obtain ⟨q, hq, hq'⟩ := ((lscOn_tendsto_iff _ _ _).1 hy).2 p
  have h1 : Tendsto (fun n => ENNReal.ofReal C * y n (q n)) atTop (𝓝 (ENNReal.ofReal C * y₀ p)) :=
    ENNReal.Tendsto.const_mul hq' (Or.inr ENNReal.ofReal_ne_top)
  rw [← h1.liminf_eq]
  exact (((lscOn_tendsto_iff _ _ _).1 hx).1 q p hq).trans (liminf_le_liminf (h.mono fun n hn => hn (q n)))

theorem le_of_exp_mul {ξ k : ℝ} {a b : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal (Real.exp (ξ * (k * ε))) * b) : a ≤ b := by
  have h2 : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (ξ * (k * ε))) := ENNReal.continuous_ofReal.comp (by fun_prop)
  have h3 := h2.tendsto 0
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one] at h3
  have h4 := ENNReal.Tendsto.mul_const (b := b) (h3.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (Or.inl one_ne_zero)
  rw [one_mul] at h4
  exact ge_of_tendsto h4 (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

theorem exp_mul_exp_mul (ξ a b : ℝ) (z : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (ξ * a)) * (ENNReal.ofReal (Real.exp (ξ * b)) * z) = ENNReal.ofReal (Real.exp (ξ * (a + b))) * z := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-- Weights which are close on `U` give internal metrics on `U` which are close. -/
theorem intDist_tilt_le {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (f g : C(Space d, ℝ)) {U : Set (Space d)} {ε : ℝ}
    (h : ∀ x ∈ U, g x ≤ f x + ε) (x y : Space d) :
    intDist (tiltMet ξ g D) U x y ≤ ENNReal.ofReal (Real.exp (ξ * ε)) * intDist (tiltMet ξ f D) U x y := by
  have hf := weylMet_isLocallyRegular hD (ew_cont (ξ • f)) (ew_pos (ξ • f))
  have e : tiltMet ξ g D = weylMet (tiltMet ξ f D) (ew (ξ • (g - f))) := by
    refine Eq.trans ?_ (weylMet_weylMet hD (ew_cont (ξ • f)) (ew_pos (ξ • f)) (ew_cont (ξ • (g - f))) (ew_pos _)).symm
    refine congrArg (weylMet D) (funext fun z => ?_)
    change Real.exp (ξ * g z) = Real.exp (ξ * (g z - f z)) * Real.exp (ξ * f z)
    rw [← Real.exp_add]; ring_nf
  rw [e]
  refine intDist_weylMet_le_mul hf (ew_cont _) (ew_pos _) (Real.exp_pos _) (fun z hz => Real.exp_le_exp.2 ?_) x y
  exact mul_le_mul_of_nonneg_left (by have := h z hz; simp only [ContinuousMap.sub_apply]; linarith) hξ

/-- Fields which are close on `F` give `c D_u(·,·;F)` which are close. -/
theorem seqFam_le {ξ : ℝ} (hξ : 0 ≤ ξ) (c : ℕ → PosReal) {u v : ℕ → C(Space d, ℝ)} {n : ℕ} {F : Polycube d} {ε : ℝ}
    (h : ∀ x ∈ (F : Set (Space d)), u n x ≤ v n x + ε) (p : F.1 × F.1) : seqFam ξ c u n F p ≤ ENNReal.ofReal (Real.exp (ξ * ε)) * seqFam ξ c v n F p := by
  rw [seqFam, seqFam, fam_smul_pathMet, fam_smul_pathMet, mul_left_comm]
  exact mul_le_mul' le_rfl (internal_pathMet_le hξ h p)

/-- The limit points of `(c_n D_{v_n}(·,·;F))_F`, if (13.2) holds for `c_n D_{u_n}`, and `v_n - u_n → f`. -/
theorem limit_mem {ξ : ℝ} (hξ : 0 ≤ ξ) {c : ℕ → PosReal} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {u v : ℕ → C(Space d, ℝ)}
    (hlim : TendstoSandwich ξ (fun n => smulMet (c n) (pathMet ξ (u n))) D) {f : C(Space d, ℝ)}
    (hv : TendstoLocallyUniformly (fun n => ⇑(v n - u n)) f atTop) {M : FamLSC d} (hM : MapClusterPt M atTop (seqFam ξ c v)) :
    M ∈ sandwichSet (tiltMet ξ f D) := by
  have := metrizableSpace_famLSC (d := d)
  obtain ⟨φ, hφ, hMφ⟩ := MapClusterPt.tendsto_subseq hM
  have key : ∀ (F : Polycube d) (ε : ℝ), 0 < ε → ∃ (g : C(Space d, ℝ)) (N : FamLSC d), (∀ x ∈ (F : Set (Space d)), |f x - g x| ≤ ε) ∧
      N ∈ sandwichSet (tiltMet ξ g D) ∧ (∀ p, M F p ≤ ENNReal.ofReal (Real.exp (ξ * (2 * ε))) * N F p) ∧
      ∀ p, N F p ≤ ENNReal.ofReal (Real.exp (ξ * (2 * ε))) * M F p := fun F ε hε => by
    obtain ⟨g, hg⟩ := exists_poly_near f F.isCompact hε
    have hreg : IsLocallyRegular (tiltMet ξ (polyC g) D) := weylMet_isLocallyRegular hD (ew_cont (ξ • polyC g)) (ew_pos (ξ • polyC g))
    obtain ⟨N, ψ, hψ, hN⟩ := exists_subseq_fam (seqFam ξ c (fun n => u n + polyC g) ∘ φ)
    have h0 : Tendsto (seqFam ξ c fun n => u n + polyC g) atTop (𝓝ˢ (sandwichSet (tiltMet ξ (polyC g) D))) := by
      refine (hlim g).congr fun n => ?_
      change (tiltMet ξ (polyC g) (smulMet (c n) (pathMet ξ (u n)))).fam = _
      rw [tilt_path]; rfl
    have hNm : N ∈ sandwichSet (tiltMet ξ (polyC g) D) :=
      mem_of_mapClusterPt (isCompact_sandwichSet hreg) h0 (hN.mapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop)
    have hev : ∀ᶠ n in atTop, ∀ x ∈ (F : Set (Space d)), |f x - (v n x - u n x)| < ε :=
      Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact F.isCompact).1 hv.tendstoLocallyUniformlyOn) ε hε
    have hev' : ∀ᶠ n in atTop, ∀ x ∈ (F : Set (Space d)), |v n x - (u n x + polyC g x)| ≤ 2 * ε := hev.mono fun n hn x hx => by
      have h1 := abs_lt.1 (hn x hx)
      have h2 : |f x - polyC g x| ≤ ε := hg x hx
      have h2 := abs_le.1 h2
      exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have ht := (hφ.comp hψ).tendsto_atTop
    have hM' := tendsto_pi_nhds.1 (hMφ.comp hψ.tendsto_atTop) F
    have hN' := tendsto_pi_nhds.1 hN F
    refine ⟨polyC g, N, hg, hNm, le_mul_of_tendsto hM' hN' ((ht.eventually hev').mono fun n hn p => ?_),
      le_mul_of_tendsto hN' hM' ((ht.eventually hev').mono fun n hn p => ?_)⟩
    · exact seqFam_le hξ c (u := v) (v := fun n => u n + polyC g) (fun x hx => by
        have h5 := (abs_le.1 (hn x hx)).2
        simp only [Function.comp_apply] at h5
        change v _ x ≤ u _ x + polyC g x + 2 * ε
        linarith) p
    · exact seqFam_le hξ c (u := fun n => u n + polyC g) (v := v) (fun x hx => by
        have h5 := (abs_le.1 (hn x hx)).1
        simp only [Function.comp_apply] at h5
        change u _ x + polyC g x ≤ v _ x + 2 * ε
        linarith) p
  refine ⟨fun F p => le_of_exp_mul (ξ := ξ) (k := 3) fun ε hε => ?_, fun F F₀ h p => le_of_exp_mul (ξ := ξ) (k := 3) fun ε hε => ?_⟩
  · obtain ⟨g, N, h1, h2, -, h4⟩ := key F ε hε
    calc intDist (tiltMet ξ f D) F p.1 p.2 ≤ ENNReal.ofReal (Real.exp (ξ * ε)) * intDist (tiltMet ξ g D) F p.1 p.2 :=
          intDist_tilt_le hξ hD g f (fun x hx => by linarith [(abs_le.1 (h1 x hx)).2]) _ _
      _ ≤ ENNReal.ofReal (Real.exp (ξ * ε)) * (ENNReal.ofReal (Real.exp (ξ * (2 * ε))) * M F p) := mul_le_mul' le_rfl ((h2.1 F p).trans (h4 p))
      _ = _ := by rw [exp_mul_exp_mul]; ring_nf
  · obtain ⟨g, N, h1, h2, h3, -⟩ := key F ε hε
    have hsub : (F₀ : Set (Space d)) ⊆ F := fun x hx => interior_subset (h hx)
    calc _ ≤ ENNReal.ofReal (Real.exp (ξ * (2 * ε))) * intDist (tiltMet ξ g D) F₀ p.1 p.2 := (h3 _).trans (mul_le_mul' le_rfl (h2.2 F F₀ h p))
      _ ≤ ENNReal.ofReal (Real.exp (ξ * (2 * ε))) * (ENNReal.ofReal (Real.exp (ξ * ε)) * intDist (tiltMet ξ f D) F₀ p.1 p.2) :=
          mul_le_mul' le_rfl (intDist_tilt_le hξ hD f g (fun x hx => by linarith [(abs_le.1 (h1 x (hsub hx))).1]) _ _)
      _ = _ := by rw [exp_mul_exp_mul]; ring_nf

end NonposCharge.Proofs.Gdf13
