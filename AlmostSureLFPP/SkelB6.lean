import AlmostSureLFPP.SkelB5
import AlmostSureLFPP.SkelD5
import AlmostSureLFPP.NeaSharp

/-!
# The heat kernel: `f ∗ p_{ε²/2}` as a continuous function; units and fields

`StHeatF`: `f ∗ p_{ε²/2}` is continuous and converges to `f` locally uniformly. The steps B12, B13 give `StAsc d` (`SkelD3`) and `StB13h` (`SkelD5`): `asc_of_ch`, `b13h_of_ch` in `SkelChSeamB`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-- the cutoffs of a bounded continuous `f` converge to `f` locally uniformly -/
theorem tendsto_cutF (o : Option (Mollifier d)) (f : C(Space d, ℝ)) : Tendsto (fun ε => cutF o ε f) Assembly.smallScales (𝓝 f) := by
  cases o with
  | none => exact tendsto_const_nhds
  | some κ =>
    obtain ⟨ρ, hρ⟩ := exists_support κ
    have hρ' : ∀ z ∈ tsupport κ.1, ‖z‖ ≤ max ρ 1 := fun z hz => (mem_closedBall_zero_iff.1 (hρ hz)).trans (le_max_left _ _)
    have h1 : 0 < max ρ 1 := lt_max_of_lt_right one_pos
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK'.uniformContinuousOn_of_continuous f.continuous.continuousOn) (e / 2) (by linarith)
    have hs : ∀ᶠ ε : Scale in Assembly.smallScales, ε.1 < min 1 δ / (2 * max ρ 1) := (tendsto_comap (f := (Subtype.val : Scale → ℝ))).eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hs] with ε hε x hx
    have h2 : max ρ 1 * ε.1 < min 1 δ := by
      rw [lt_div_iff₀ (by positivity)] at hε
      nlinarith [ε.2, mul_pos h1 ε.2]
    have h3 := Nea.abs_mollify_sub_le κ ε hρ' f (M := e / 2) x fun y hy => by
      have h4 : dist y x < min 1 δ := by rw [dist_comm, dist_eq_norm]; exact hy.trans_lt h2
      have h5 := h y (Metric.mem_cthickening_of_dist_le y x 1 K hx (h4.le.trans (min_le_left _ _))) x (Metric.self_subset_cthickening K hx) (h4.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at h5; exact h5.le
    rw [dist_comm, Real.dist_eq]
    exact (show |cutF (some κ) ε f x - f x| ≤ e / 2 from h3).trans_lt (by linarith)

theorem abs_cutF_le (o : Option (Mollifier d)) (ε : Scale) {f : C(Space d, ℝ)} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x : Space d) : |cutF o ε f x| ≤ 3 * B := by
  have h0 := (abs_nonneg _).trans (hB x)
  cases o with
  | none => exact (hB x).trans (by linarith)
  | some κ =>
    obtain ⟨ρ, hρ⟩ := exists_support κ
    have h := Nea.abs_mollify_sub_le κ ε (fun z hz => mem_closedBall_zero_iff.1 (hρ hz)) f (M := 2 * B) x fun y _ => (abs_sub _ _).trans (by linarith [hB x, hB y])
    have h' : |cutF (some κ) ε f x - f x| ≤ 2 * B := h
    have := abs_add_le (cutF (some κ) ε f x - f x) (f x)
    rw [sub_add_cancel] at this
    linarith [hB x]

/-- `a⁻¹ D^{φ+g}` with the normalized field -/
theorem nfld_add {ψ a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (φ g : C(Space d, ℝ)) (p : Space d × Space d) : lfppDist ψ (nfld ψ a φ + g) p = ENNReal.ofReal a⁻¹ * lfppDist ψ (fun x => φ x + g x) p := by
  have h := pathMet_nfld hψ ha (φ + g) p
  have e : nfld ψ a (φ + g) = nfld ψ a φ + g := by rw [nfld, nfld]; abel
  rw [e, show pathMet ψ (nfld ψ a φ + g) p = lfppDist ψ (nfld ψ a φ + g) p from pathMet_apply ψ _ p.1 p.2] at h
  exact h

theorem nfld_eq {ψ a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (φ : C(Space d, ℝ)) (p : Space d × Space d) : lfppDist ψ (nfld ψ a φ) p = ENNReal.ofReal a⁻¹ * lfppDist ψ φ p :=
  (pathMet_apply ψ _ p.1 p.2).symm.trans (pathMet_nfld hψ ha φ p)

/-- **the heat convolution of a bounded continuous function** is continuous and converges to it locally uniformly -/
def StHeatF : Prop := ∀ f : Space 2 →ᵇ ℝ, ∃ g : Scale → C(Space 2, ℝ), (∀ ε x, g ε x = heatConv ε f x) ∧ Tendsto g Assembly.smallScales (𝓝 f.toContinuousMap)

end AlmostSureLFPP.Skel
