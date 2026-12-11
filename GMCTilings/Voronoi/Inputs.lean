import GMCTilings.Voronoi.LocalGeometry

/-!
# Discharged inputs of block G

`poissonInput`: the input `PoissonInput` of block J. `retainedTilingInput` is in `GMCTilings/Voronoi/LocalGeometry.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GMCTilings.Voronoi

/-- **The input `PoissonInput` of block J.** -/
theorem poissonInput : PoissonInput where
  spec := fun M _ _ => GMCTilings.Poisson.pppLaw_spec M
  measurable_apply := fun hB _ _ _ hI hσ => GMCTilings.Poisson.measurable_pppLaw_apply hB hI hσ

end GMCTilings.Voronoi
