import PositiveQMetric.S06.PenaltyLipschitz
import PositiveQMetric.S06.MultiplicativeBounds
import PositiveQMetric.S06.FunctionalField

/-!
# Cameron--Martin shift orbits of the actual network functional

SV-06.11, Lemma 6.1, paper pp. 26--27, text lines 1423--1437.
The sharp-field shift uses the literal white-noise band vectors. The terminal
field kernel is a parameter, to permit both the full convolution kernel and
its coarse orthogonal projection. The probability sample is never modeled
as a vector of the white-noise Hilbert space.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

def s06_shiftContinuousField {d : ℕ} (K : NoiseKernel d)
    (H : ℕ → C(Space d, ℝ)) (v : WhiteNoiseIndex d) (k : ℕ) : C(Space d, ℝ) :=
  ⟨s06_shiftField K (fun j => H j) v k,
    s06_continuous_shiftField K _ (fun j => (H j).continuous) v k⟩

def s06_shiftTerminalField {d : ℕ} (X : C(Space d, ℝ))
    (q : C(Space d, WhiteNoiseIndex d)) (v : WhiteNoiseIndex d) : C(Space d, ℝ) :=
  ⟨fun x => X x + inner ℝ (q x) v,
    X.continuous.add (q.continuous.inner continuous_const)⟩

theorem s06_shiftContinuousField_sub {d : ℕ} (K : NoiseKernel d)
    (H : ℕ → C(Space d, ℝ)) (u v : WhiteNoiseIndex d) :
    s06_shiftContinuousField K (s06_shiftContinuousField K H u) (v-u) =
      s06_shiftContinuousField K H v := by
  funext k
  ext x
  simp only [s06_shiftContinuousField, ContinuousMap.coe_mk, s06_shiftField,
    inner_sub_right]
  ring

/-- A point kernel norm estimate yields the two density comparisons needed
before taking the infimum over the actual marked networks. -/
theorem s06_shiftDensity_le {d : ℕ} (ξ : ℝ) (X : C(Space d, ℝ))
    (q : C(Space d, WhiteNoiseIndex d)) (u v : WhiteNoiseIndex d)
    {A s : ℝ} {x : Space d} (hq : ‖q x‖ ≤ A)
    (hs : |ξ| * A * ‖v-u‖ ≤ s) :
    (s06_fieldDensity ξ (s06_shiftTerminalField X q v)).val x ≤
      Real.exp s * (s06_fieldDensity ξ (s06_shiftTerminalField X q u)).val x := by
  have hinner := abs_real_inner_le_norm (q x) (v-u)
  have hb : |ξ * inner ℝ (q x) (v-u)| ≤ |ξ| * A * ‖v-u‖ := by
    rw [abs_mul]
    have hqmul := mul_le_mul_of_nonneg_right hq (norm_nonneg (v-u))
    have hmul := mul_le_mul_of_nonneg_left hqmul (abs_nonneg ξ)
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg ξ)).trans
      (by simpa only [mul_assoc] using hmul)
  change Real.exp (ξ * (X x + inner ℝ (q x) v)) ≤
    Real.exp s * Real.exp (ξ * (X x + inner ℝ (q x) u))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hi := (le_abs_self (ξ * inner ℝ (q x) (v-u))).trans (hb.trans hs)
  rw [inner_sub_right] at hi
  nlinarith

/-- The constant is chosen before the graph, cutoffs, continuous base fields,
and penalty parameter. In particular it is independent of a fixed fine field. -/
theorem s06_exists_networkF_shift_bound {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m n : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x-T.center i‖ ≤ CW * (2:ℝ)^(-(m:ℝ))) →
      (∀ i, cI * (2:ℝ)^(-(m:ℝ)) ≤ T.right i-T.left i) →
      ∀ (ξ α : ℝ) (X : C(Space d, ℝ)) (H : ℕ → C(Space d, ℝ))
        (q : C(Space d, WhiteNoiseIndex d)) (A : ℝ),
      0 ≤ A → (∀ x ∈ T.ambient, ‖q x‖ ≤ A) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter) (u v : WhiteNoiseIndex d),
      |Real.log (networkF T
          (s06_fieldDensity ξ (s06_shiftTerminalField X q v))
          (fun i => s06_fieldBarrier (s06_shiftContinuousField K H v) m n (T.center i) α)
          C lam) -
        Real.log (networkF T
          (s06_fieldDensity ξ (s06_shiftTerminalField X q u))
          (fun i => s06_fieldBarrier (s06_shiftContinuousField K H u) m n (T.center i) α)
          C lam)| ≤ (|ξ| *A + lam.val*B)*‖v-u‖ := by
  obtain ⟨B, hB, hU⟩ := s06_exists_sectionPenalty_shift_bound K hCW hcI
  refine ⟨B, hB, ?_⟩
  intro m n T hmn htarget hlen ξ α X H q A hA hq C lam u v
  have hlam : 0 ≤ lam.val := zero_le_one.trans lam.property
  have hBterm : 0 ≤ lam.val*B*‖v-u‖ := by positivity
  have hAterm : 0 ≤ |ξ| *A*‖v-u‖ := by positivity
  apply networkF_abs_log_sub_le
  · intro x hx
    exact s06_shiftDensity_le ξ X q u v (hq x hx) (by nlinarith)
  · intro x hx
    have hh := s06_shiftDensity_le ξ X q v u (hq x hx)
      (s := (|ξ| *A+lam.val*B)*‖v-u‖)
      (by rw [norm_sub_rev u v]; nlinarith)
    exact hh
  · intro G i
    have hu := hU m n (T.center i) (G.mark i) (T.coordinate i)
      (T.left i) (T.right i) α
      (fun k => s06_shiftContinuousField K H u k) (v-u) hmn
      (fun k _ => (s06_shiftContinuousField K H u k).continuous)
      (G.covers i)
      (fun x hx => htarget i x (G.mark_subset_target i hx)) (hlen i)
    have heq : s06_shiftField K (fun k => s06_shiftContinuousField K H u k) (v-u) =
        (fun k => (s06_shiftContinuousField K H v k : Space d → ℝ)) := by
      funext k x
      have hh := congrArg (fun F => F k x) (s06_shiftContinuousField_sub K H u v)
      exact hh
    rw [heq] at hu
    change |G.penalty (s06_fieldBarrier (s06_shiftContinuousField K H v)
        m n (T.center i) α) i -
      G.penalty (s06_fieldBarrier (s06_shiftContinuousField K H u)
        m n (T.center i) α) i| ≤ B*‖v-u‖ at hu
    exact (mul_le_mul_of_nonneg_left hu hlam).trans (by nlinarith)

/-- Squaring the sum of the density and penalty constants gives precisely
the variance order in Lemma 6.1. -/
theorem s06_shift_coefficient_sq_le {ξ V B k lam : ℝ}
    (hV : 0 ≤ V) (hk : 0 ≤ k) (hB : 0 ≤ B) (hlam : 0 ≤ lam) :
    (|ξ| * Real.sqrt (V * (k+1)) + lam * B)^2 ≤
      (2 * ξ^2 * V + 2 * B^2 + 1) * (k+1+lam^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ V * (k+1) by positivity)
  have hξ := sq_abs ξ
  have hsum := sq_nonneg (|ξ| * Real.sqrt (V*(k+1)) - lam*B)
  have hcross₁ : 0 ≤ (2 * ξ^2 * V) * lam^2 := by positivity
  have hcross₂ : 0 ≤ (2 * B^2) * (k+1) := by positivity
  nlinarith [sq_nonneg ξ, sq_nonneg B, sq_nonneg lam]

/-- Full-field orbit Lipschitz bound. `k = n` gives the full bound; a
projected point kernel with `k = K` gives the coarse bound below. -/
theorem s06_exists_logF_orbit_lipschitz {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ)
    {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x-T.center i‖ ≤ CW*(2:ℝ)^(-(m:ℝ))) →
      (∀ i, cI*(2:ℝ)^(-(m:ℝ)) ≤ T.right i-T.left i) →
      ∀ (α : ℝ) (X : C(Space d, ℝ)) (H : ℕ → C(Space d, ℝ))
        (q : C(Space d, WhiteNoiseIndex d)),
      (∀ x ∈ T.ambient, ‖q x‖^2 ≤ V*((k:ℝ)+1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter),
      LipschitzWith (Real.toNNReal (Real.sqrt (D*((k:ℝ)+1+lam.val^2))))
        (fun v : WhiteNoiseIndex d => Real.log (networkF T
          (s06_fieldDensity ξ (s06_shiftTerminalField X q v))
          (fun i => s06_fieldBarrier (s06_shiftContinuousField K H v) m n (T.center i) α)
          C lam)) := by
  obtain ⟨B,hB,hshift⟩ := s06_exists_networkF_shift_bound K hCW hcI
  let D := 2*ξ^2*V+2*B^2+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro m n k T hmn htarget hlen α X H q hq C lam
  have hlam : 0 ≤ lam.val := zero_le_one.trans lam.property
  have hsqrt : 0 ≤ Real.sqrt (V*((k:ℝ)+1)) := Real.sqrt_nonneg _
  have hqn (x : Space d) (hx : x ∈ T.ambient) :
      ‖q x‖ ≤ Real.sqrt (V*((k:ℝ)+1)) := by
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (hq x hx)
  have hcoef := s06_shift_coefficient_sq_le (ξ:=ξ) hV.le
    (Nat.cast_nonneg k) hB.le hlam
  have hcoef' : |ξ| * Real.sqrt (V*((k:ℝ)+1))+lam.val*B ≤
      Real.sqrt (D*((k:ℝ)+1+lam.val^2)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact hcoef
  apply LipschitzWith.of_dist_le_mul
  intro v u
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (hshift m n T hmn htarget hlen ξ α X H q _ hsqrt hqn C lam u v).trans
    (mul_le_mul_of_nonneg_right hcoef' (norm_nonneg _))

/-- Restricting to a coarse Hilbert subspace replaces only the point-kernel
variance by its projected variance. The base fields remain arbitrary, so
this constant does not depend on the fixed fine-noise realization. -/
theorem s06_exists_coarse_logF_orbit_lipschitz {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ)
    {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x-T.center i‖ ≤ CW*(2:ℝ)^(-(m:ℝ))) →
      (∀ i, cI*(2:ℝ)^(-(m:ℝ)) ≤ T.right i-T.left i) →
      ∀ (α : ℝ) (X : C(Space d, ℝ)) (H : ℕ → C(Space d, ℝ))
        (q : C(Space d, WhiteNoiseIndex d)) (S : Submodule ℝ (WhiteNoiseIndex d))
        [S.HasOrthogonalProjection],
      (∀ x ∈ T.ambient, ‖S.starProjection (q x)‖^2 ≤ V*((k:ℝ)+1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter),
      LipschitzWith (Real.toNNReal (Real.sqrt (D*((k:ℝ)+1+lam.val^2))))
        (fun v : S => Real.log (networkF T
          (s06_fieldDensity ξ (s06_shiftTerminalField X q v.val))
          (fun i => s06_fieldBarrier (s06_shiftContinuousField K H v.val) m n (T.center i) α)
          C lam)) := by
  obtain ⟨D,hD,hfull⟩ := s06_exists_logF_orbit_lipschitz K hCW hcI ξ hV
  refine ⟨D,hD,?_⟩
  intro m n k T hmn htarget hlen α X H q S hS hq C lam
  let qP : C(Space d, WhiteNoiseIndex d) :=
    ⟨fun x => S.starProjection (q x), S.starProjection.continuous.comp q.continuous⟩
  have h := hfull m n k T hmn htarget hlen α X H qP hq C lam
  have heq (v : S) : s06_shiftTerminalField X q v.val =
      s06_shiftTerminalField X qP v.val := by
    ext x
    change X x + inner ℝ (q x) v.val = X x + inner ℝ (S.starProjection (q x)) v.val
    rw [Submodule.starProjection_apply, ← S.coe_inner,
      S.inner_orthogonalProjectionOnto_eq_of_mem_right v (q x)]
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [heq u, heq v]
  exact h.dist_le_mul u.val v.val

end PositiveQMetric

#print axioms PositiveQMetric.s06_exists_networkF_shift_bound
#print axioms PositiveQMetric.s06_exists_logF_orbit_lipschitz
#print axioms PositiveQMetric.s06_exists_coarse_logF_orbit_lipschitz
