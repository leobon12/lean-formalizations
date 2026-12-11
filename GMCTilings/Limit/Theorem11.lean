import GMCTilings.Limit.Step

/-!
# Theorem 1.1 modulo the named inputs

`theorem11_of_inputs` proves `Theorem11Statement` from `Theorem11Inputs`: clause (a) is `NormalizerInput` (T3 Proposition 4.4); clauses (b), (c), (d) are `ConeData.tendstoZeroInProb_interp`, `tendstoZeroInProb_annealed`, `tendstoZeroInProb_step`, `tendstoZeroInProb_stepAnnealed`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GMCTilings

/-- **Theorem 1.1 modulo the named inputs.** -/
theorem theorem11_of_inputs (H : Theorem11Inputs) : Theorem11Statement := by
  intro d γ hγ Ω _ P _ h hcone pts hcox
  obtain ⟨G, hGm, hGgood, hGfull, hGker⟩ := H.good.exists_good d γ hγ
  have D : ConeData d γ P h G := ⟨H, hγ, hcone, hGm, hGgood, hGfull Ω _ P inferInstance h hcone, hGker⟩
  exact ⟨H.normalizer d γ hγ Ω _ P inferInstance h hcone, D.tendstoZeroInProb_interp hcox, D.tendstoZeroInProb_annealed hcox,
    D.tendstoZeroInProb_step hcox, D.tendstoZeroInProb_stepAnnealed hcox⟩

end GMCTilings
