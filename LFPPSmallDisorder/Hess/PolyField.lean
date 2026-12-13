import LFPPSmallDisorder.Defs.Periodic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# H3 — The polynomial field (`HESS:def-polyfield`, `HESS:lemS3`)

LS-HESS §3 (blueprint `blueprint/LS-HESS.md` L199–L213), node HT1 of §9.

* `polyIdx m K = Σ k : Fin (K+1), (Fin k → Fin m)` indexes the coordinates of
  `E_{m,K} = ⊕_{k ≤ K} (ℝ^m)^{⊗k}`; the coordinate `⟨k, i⟩` of `x^{⊗k}` is `∏_j x_{i_j}`.
* `polyFeat m K c x = ψ(x) = (√(m c_k / m^k) · x^{⊗k})_{k ≤ K}` (for `m ≥ 1`,
  `√(m c_k/m^k) = √c_k m^{(1-k)/2}`, `polyCoef_eq`).
* `polyField m K c J x = H(x) = ⟨ψ(x), J⟩ = Σ_k √c_k m^{(1-k)/2} ⟨J_k, x^{⊗k}⟩`; with `J` standard
  Gaussian on `E_{m,K}` (`ProbabilityTheory.stdGaussian`) this is the polynomial field.
* `polyFeatSites`, `polyEnergy`: the `M` independent site copies `Ψ(u) = (ψ(u_j))_j` and
  `F(u) = Σ_j H_j(u_j) − (a/2h) Σ_j |u_{j+1} − u_j|²`, with one standard Gaussian vector on
  `⊕_j E_{m,K}` (its blocks are the independent copies `J^{(j)}`).
* Lemma S3: `inner_polyFeat` (`⟨ψ x, ψ y⟩ = m ξ_K(x·y/m)`), `integral_polyField_mul`
  (`E H(x)H(y) = m ξ_K(x·y/m)`), `inner_polyFeatSites` (`⟨Ψ u, Ψ w⟩ = polyCov`).
* Headline `P_H3_exists_polyField`: `ψ` reindexed to `EuclideanSpace ℝ (Fin N)`.

Packet P-LS-H3 of `planning/PACKETS-LS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)

/-- Index set of the coordinates of `E_{m,K} = ⊕_{k ≤ K} (ℝ^m)^{⊗k}`. -/
abbrev polyIdx (m K : ℕ) : Type := Σ k : Fin (K + 1), (Fin k → Fin m)

/-- The coefficient `√(m c_k / m^k)` of `x^{⊗k}` in `ψ(x)` (`= √c_k m^{(1-k)/2}` for `m ≥ 1`). -/
def polyCoef (m : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ := Real.sqrt (m * c k / (m : ℝ) ^ k)

/-- The feature map `ψ(x) = (√(m c_k/m^k) x^{⊗k})_{k ≤ K}` of LS-HESS Lemma S3. -/
def polyFeat (m K : ℕ) (c : ℕ → ℝ) (x : Rd m) : EuclideanSpace ℝ (polyIdx m K) :=
  WithLp.toLp 2 (fun i => polyCoef m c i.1 * ∏ j, x (i.2 j))

/-- The polynomial field `H(x) = ⟨ψ(x), J⟩` (`HESS:def-polyfield`); `J` is meant to be standard
Gaussian on `E_{m,K}`. -/
def polyField (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K)) (x : Rd m) : ℝ :=
  inner ℝ (polyFeat m K c x) J

/-- The site feature map `Ψ(u) = (ψ(u_j))_j ∈ ⊕_j E_{m,K}`. -/
def polyFeatSites (m M K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m) :
    EuclideanSpace ℝ (Fin M × polyIdx m K) :=
  WithLp.toLp 2 (fun p => polyFeat m K c (u p.1) p.2)

/-- `F(u) = Σ_j H_j(u_j) − (a/2h) Σ_j |u_{j+1} − u_j|²`, where `Σ_j H_j(u_j) = ⟨Ψ(u), J⟩` and the
blocks `J_j` of `J` are the independent site copies (`HESS:def-polyfield`). -/
def polyEnergy (m M K : ℕ) (c : ℕ → ℝ) (a h : ℝ) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (u : Fin M → Rd m) : ℝ :=
  inner ℝ (polyFeatSites m M K c u) J - a / (2 * h) * ∑ j, ‖u (finRotate M j) - u j‖ ^ 2

theorem polyFeat_apply (m K : ℕ) (c : ℕ → ℝ) (x : Rd m) (i : polyIdx m K) :
    polyFeat m K c x i = polyCoef m c i.1 * ∏ j, x (i.2 j) := rfl

theorem polyFeatSites_apply (m M K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m)
    (p : Fin M × polyIdx m K) : polyFeatSites m M K c u p = polyFeat m K c (u p.1) p.2 := rfl

/-- For `m ≥ 1` and `c_k ≥ 0`: `√(m c_k/m^k) = √c_k · m^{(1-k)/2}` (the source's coefficient). -/
theorem polyCoef_eq (m : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (k : ℕ) (hc : 0 ≤ c k) :
    polyCoef m c k = Real.sqrt (c k) * (m : ℝ) ^ ((1 - (k : ℝ)) / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) * c k / (m : ℝ) ^ k = c k * (m : ℝ) ^ (1 - (k : ℝ)) := by
    rw [Real.rpow_sub hm0, Real.rpow_one, Real.rpow_natCast]; ring
  rw [polyCoef, h1, Real.sqrt_mul hc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le]
  ring_nf

/-- `⟨x, y⟩ = Σ_i x_i y_i` on `ℝ^m`. -/
theorem inner_rd_eq_sum (m : ℕ) (x y : Rd m) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- `ψ` is smooth (each coordinate is a monomial). -/
theorem contDiff_polyFeat (m K : ℕ) (c : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (polyFeat m K c) := by
  rw [contDiff_piLp]
  intro i
  simp only [polyFeat_apply]
  exact contDiff_const.mul (contDiff_prod fun j _ => contDiff_piLp_apply (p := 2))

/-- **Lemma S3** (`HESS:lemS3`, Gram form): `⟨ψ(x), ψ(y)⟩ = m Σ_{k ≤ K} c_k (x·y/m)^k`. -/
theorem inner_polyFeat (m K : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (x y : Rd m) :
    inner ℝ (polyFeat m K c x) (polyFeat m K c y)
      = m * ∑ k ∈ Finset.range (K + 1), c k * (inner ℝ x y / m) ^ k := by
  have hsq : ∀ k, polyCoef m c k * polyCoef m c k = m * c k / (m : ℝ) ^ k := fun k =>
    Real.mul_self_sqrt (by have := hc k; positivity)
  rw [PiLp.inner_apply, Fintype.sum_sigma, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ∑ f : Fin (k : ℕ) → Fin m, ∏ j, (y (f j) * x (f j)) = (inner ℝ x y) ^ (k : ℕ) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (k : ℕ)) (a : Fin m) => y a * x a), inner_rd_eq_sum]
    simp [Finset.prod_const, mul_comm]
  calc ∑ f : Fin (k : ℕ) → Fin m, inner ℝ (polyFeat m K c x ⟨k, f⟩) (polyFeat m K c y ⟨k, f⟩)
      = ∑ f : Fin (k : ℕ) → Fin m, (polyCoef m c k * polyCoef m c k) * ∏ j, (y (f j) * x (f j)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [polyFeat_apply, Finset.prod_mul_distrib]
        simp
        ring
    _ = m * (c k * (inner ℝ x y / m) ^ (k : ℕ)) := by
        rw [← Finset.mul_sum, hpow, hsq, div_pow]; ring

/-- Site form of Lemma S3: `⟨Ψ(u), Ψ(w)⟩ = polyCov m M c K u w`. -/
theorem inner_polyFeatSites (m M K : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (u w : Fin M → Rd m) :
    inner ℝ (polyFeatSites m M K c u) (polyFeatSites m M K c w) = polyCov m M c K u w := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, polyCov]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← inner_polyFeat m K c hc (u j) (w j), PiLp.inner_apply]
  rfl

/-- `E ⟨a, J⟩⟨b, J⟩ = ⟨a, b⟩` for `J` standard Gaussian on a finite-dimensional space. -/
theorem integral_inner_mul_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a b : E) :
    ∫ z, inner ℝ a z * inner ℝ b z ∂(stdGaussian E) = inner ℝ a b := by
  have h := covarianceBilin_apply (μ := stdGaussian E) (IsGaussian.memLp_two_id) a b
  rw [covarianceBilin_stdGaussian] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  exact h.symm

/-- **Lemma S3** (`HESS:lemS3`, covariance form): `E H(x)H(y) = m Σ_{k ≤ K} c_k (x·y/m)^k` for
`J` standard Gaussian on `E_{m,K}`. -/
theorem integral_polyField_mul (m K : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (x y : Rd m) :
    ∫ J, polyField m K c J x * polyField m K c J y ∂(stdGaussian (EuclideanSpace ℝ (polyIdx m K)))
      = m * ∑ k ∈ Finset.range (K + 1), c k * (inner ℝ x y / m) ^ k := by
  rw [← inner_polyFeat m K c hc x y]
  exact integral_inner_mul_inner_stdGaussian _ _

/-- **H3** (`HESS:def-polyfield`, `HESS:lemS3`): a `C²` feature map of the polynomial kernel
`m ξ_K(x·y/m)`, `ξ_K(p) = Σ_{k ≤ K} c_k p^k`, into a Euclidean space `ℝ^N`. -/
theorem P_H3_exists_polyField (m K : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∃ (N : ℕ) (ψ : Rd m → EuclideanSpace ℝ (Fin N)), ContDiff ℝ 2 ψ ∧
      ∀ x y : Rd m, inner ℝ (ψ x) (ψ y) = m * ∑ k ∈ Finset.range (K + 1), c k * (inner ℝ x y / m) ^ k := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (polyIdx m K))
  refine ⟨Fintype.card (polyIdx m K), fun x => e (polyFeat m K c x), ?_, fun x y => ?_⟩
  · exact e.toContinuousLinearEquiv.contDiff.comp (contDiff_polyFeat m K c)
  · rw [LinearIsometryEquiv.inner_map_map]
    exact inner_polyFeat m K c hc x y

end LFPPSmallDisorder
