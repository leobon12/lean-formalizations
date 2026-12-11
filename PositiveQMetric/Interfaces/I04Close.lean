import PositiveQMetric.Interfaces.I04Moments
import PositiveQMetric.Interfaces.I04CloseExponent
import PositiveQMetric.Interfaces.I04CloseRegularization

/-!
# IF-04-c: interface I04 with its landed inputs discharged

`i04_holds` (IF-04, `I04Moments.lean`, unchanged) proves `PointMomentsStatement p` from three named
inputs. Two of them are now theorems:

* `I04UpperPointExponentInput_holds` (`I04CloseExponent.lean`): from IF-02's Lemma 2.7 comparison
  `i02_reference_bound_on` and the proved I02 exponent `i02_exponent`;
* `I04RegularizationInput_holds` (`I04CloseRegularization.lean`): from IF-02's field error
  `i02_field_error` (Lemma 2.6 with (2.3)) on F-0's sphere-pinned source field.

The third, `I04SharpPointMomentsInput p` (Lemma 4.5, (4.10), sharp model, single buffered geometry,
blueprint SV-04.15), is the hypothesis of `i04_holds_of_sharpMoments` below. It is itself proved in
`I04CloseConv.lean` (`I04SharpPointMomentsInput_holds`, via the stationary model of
`I04CloseStationary.lean` and PR-SV-04's `point_moment_upper_of_mesh`), which also exports the
input-free `i04_holds_unconditional` and `i04_holds_all`. This module and its imports use committed
files only; `I04CloseConv.lean` additionally imports PR-SV-04's S04 point-moment files.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.Interfaces

open Assembly

/-- **Interface I04 with the exponent and regularization inputs discharged.** The only hypothesis is
SV-04.15 ((4.10), sharp model, single buffered geometry), proved in `I04CloseConv.lean`. -/
theorem i04_holds_of_sharpMoments (p : Parameters) (hQ : 0 < Q p)
    (hMom : I04SharpPointMomentsInput p) : PointMomentsStatement p :=
  i04_holds p hQ hMom (I04UpperPointExponentInput_holds p) (I04RegularizationInput_holds p)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i04_holds_of_sharpMoments
