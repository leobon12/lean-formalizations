import ConformalDimension.Rooting.RootIdentification
import ConformalDimension.Rooting.SingularWeylApprox

/-!
# The rooted metric as a uniform limit of metrics of cut-off insertions (packet PC4b, item 3: complement)

For Lebesgue-a.e. root `x`, almost surely, for every continuous `g`,
`D(h + ψ_{x,n} + g) → D(h + γK̄(x,·) + g)` uniformly on `ℝ^d × ℝ^d` as `n → ∞`, where
`ψ_{x,n} = cutInsCM hd γ n x` is the insertion `γK̄(x,·)` with `−log|x − ·|` cut off at the radius `1/(n+1)`
(`ae_ae_tendstoUniformly_cut`). Each `D(h + ψ_{x,n} + g)` is the metric of an LGF plus a continuous function, so the
strong properties (I)–(IV) and the measurability of `D` apply to it; this gives the rooted metric a representation by
unrooted metrics that is measurable in `(ω, x)` and stable under the laws of the noise.

Proof: `D(h + ψ_n + g) = e^{ξ(ψ_n + g)}·D(h) ≤ e^{ξ(γK̄ + g)}·D(h) = D(h + γK̄ + g)` (`cutIns_le_insFun`, identification),
and `D(h + γK̄ + g) ≤ D(h + ψ_n + g) + 2 sup_{B̄(x, 1/(n+1))} D(h + γK̄ + g)(·, x)`
(`IsLocalWeylModel.ofReal_le_weylScale_add`); the last term tends to `0` by continuity of the rooted metric at `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric GMCTilings.Normalizer
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ ξ Q : ℝ} {D : DistRd d → ContMetric d}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The cut-off insertion lies below the insertion off the root (`γ ≥ 0`). -/
theorem cutIns_le_insFun (hγ : 0 ≤ γ) {x y : Rd d} (hy : y ≠ x) (n : ℕ) :
    cutIns d γ n x y ≤ insFun d γ x y := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
  have hlog := Real.log_le_log hpos (le_max_left ‖x - y‖ (1 / ((n : ℝ) + 1)))
  simp only [cutIns, insFun, covKer]
  exact mul_le_mul_of_nonneg_left (by linarith) hγ

/-- **Uniform approximation of the rooted metric** by metrics of the field plus cut-off insertions. -/
theorem ae_ae_tendstoUniformly_cut (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, ∀ g : C(Rd d, ℝ),
      TendstoUniformly
        (fun (n : ℕ) (p : Rd d × Rd d) => (D (addFun (h ω) (cutInsCM hd γ n x + g))).1 p)
        (fun p => (D (addFun (h ω + insF γ x) g)).1 p) atTop := by
  filter_upwards [ae_ae_rooted_isLocalWeylModel hd hγ hγ2 hD hh] with x hx
  filter_upwards [hx] with ω hω g
  obtain ⟨hWh, hmod⟩ := hω
  obtain ⟨hL, hloc⟩ := hmod g
  set D₁ := D (addFun (h ω + insF γ x) g) with hD₁
  have hid := hloc.ofReal_eq_singWeylScale hL (exists_lower_insFun_add hd hγ.le hξ.le x g)
  have hcont : ContinuousAt (fun u => D₁.1 (u, x)) x :=
    (D₁.continuous_apply.comp (continuous_id.prodMk continuous_const)).continuousAt
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hcont (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [Filter.eventually_ge_atTop N] with n hn p
  have hEn : ∀ a b, ENNReal.ofReal ((D (addFun (h ω) (cutInsCM hd γ n x + g))).1 (a, b)) =
      weylScale ξ (cutInsCM hd γ n x + g) (D (h ω)) a b := fun a b => (hWh _ a b).symm
  have hrn : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hup : (D (addFun (h ω) (cutInsCM hd γ n x + g))).1 p ≤ D₁.1 p := by
    have h1 := weylScale_le_singWeylScale (M := D (h ω)) (φ := fun y => insFun d γ x y + g y)
      (x := x) (ψ := cutInsCM hd γ n x + g) (fun y hy => by
        simp only [ContinuousMap.add_apply, cutInsCM_apply]
        exact mul_le_mul_of_nonneg_left (by linarith [cutIns_le_insFun (d := d) hγ.le hy n]) hξ.le)
      p.1 p.2
    rw [← hEn, ← hid] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (D₁.nonneg _ _)).1 h1
  have hlow : D₁.1 p ≤ (D (addFun (h ω) (cutInsCM hd γ n x + g))).1 p + 2 * (ε / 3) := by
    have h2 := hloc.ofReal_le_weylScale_add (ψ := cutInsCM hd γ n x + g) (r := 1 / ((n : ℝ) + 1))
      (by positivity) (fun y hy => by
        simp only [ContinuousMap.add_apply, cutInsCM_apply]
        rw [cutIns_eq_insFun (by rwa [dist_comm, dist_eq_norm] at hy)]) (B := ε / 3)
      (fun u hu => by
        have h3 := hδε (lt_of_le_of_lt (hu.trans hrn) hN)
        rw [Real.dist_eq, D₁.apply_self, sub_zero] at h3
        exact (le_abs_self _).trans h3.le) p.1 p.2
    rw [← hEn, ← ENNReal.ofReal_add (ContMetric.nonneg _ _ _) (by positivity)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (ContMetric.nonneg _ p.1 p.2)
      (by positivity))).1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ConformalDimension.Rooting
