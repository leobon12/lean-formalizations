import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.Field.ExponentBounds

/-!
# I01: the internal median and its bounded logarithmic ratio

Positivity and uniform logarithmic growth are proved for the paper's actual
cube-internal lower median in `Field.Normalizer` and `Field.ExponentBounds`.
No analytic input or positive-Q hypothesis remains at this interface.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace PositiveQMetric.Interfaces

open Assembly

/-- I01 from the proved SV-01.18 normalizer bounds. No positive-Q hypothesis
or other interface is needed. -/
theorem i01_holds (p : Parameters) : NormalizerStatement p := by
  refine ⟨fun ε => internalPointMedian_pos ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ ε, ?_⟩
  obtain ⟨A, ε₀, _, hε₀, hε₀1, hGrowth⟩ :=
    exists_internalPointMedian_log_bounds ⟨p.d, p.dimension⟩ p.ρ
  have hval : Tendsto (fun ε : Scale => ε.1) smallScales (𝓝 (0 : ℝ)) :=
    Filter.tendsto_comap
  have hsmall : ∀ᶠ ε : Scale in smallScales, ε.1 < ε₀ :=
    hval.eventually (Iio_mem_nhds hε₀)
  have hbound : ∀ᶠ ε : Scale in smallScales,
      |Real.log (a p ε) / Real.log (1 / ε.1)| ≤ |p.ξ.1| * A := by
    filter_upwards [hsmall] with ε hε
    have hlogpos : 0 < Real.log (1 / ε.1) :=
      Real.log_pos ((one_lt_div ε.2).mpr (hε.trans hε₀1))
    rw [abs_div, abs_of_pos hlogpos, div_le_iff₀ hlogpos]
    exact hGrowth p.ξ.1 ε hε.le
  exact ⟨Filter.isBoundedUnder_of_eventually_le (hbound.mono fun _ h => (abs_le.mp h).2),
    Filter.isBoundedUnder_of_eventually_ge (hbound.mono fun _ h => (abs_le.mp h).1)⟩

end PositiveQMetric.Interfaces
