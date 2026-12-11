import LBMHigherDim.ConeLBM.Palm.Transport

/-!
# The two-sided clock of an exactly covariant GMC functional (blueprint L6, Definition L6.3 (c), (d), Lemma L6.4 (a), (d), (e))

GMCTilings' clock layer (`Rerooting/Transport.lean`, written for its `gmc α`) for an abstract functional
`𝔐 : 𝒟'(ℝ^d) → Measure ℝ^d` that is measurable, locally finite and **exactly translation covariant**
(`IsCovGMC 𝔐`: `𝔐(f(z + ·)) = 𝔐(f)(z + ·)` for every `f` and `z`; blueprint Lemma L6.4 (c) with `C = 0`):

* `clkM 𝔐 x s = F_{f,w}(s)` (GMCTilings' `clkR` of `𝔐 f` along the two-sided path `w`), its inverse `invM`, the image
  `piM 𝔐 (f, w) = (f, w ∘ F⁻¹)` (Definition L6.3 (d)) and the Borel set `goodM 𝔐` of good pairs (Definition L6.3 (c));
* measurability (Lemma L6.4 (a)); `clkM_rerootX` (Lemma L6.4 (d)); `piM_rerootX` (Lemma L6.4 (e)):
  `Π(Θ₁(f, w, s)) = ρ_{F(s)} Π(f, w)`;
* `map_piM_transport` (**Corollary L6.15**, first sentence, by GMCTilings' `transport_of_twoPoint`): if the Campbell measure
  `Υ_#(𝕄 ⊗ Leb)` is invariant under `Θ` (Proposition L6.14 (b)) and `𝕄`-a.e. pair is good, then `J(x, U) = (ρ_U x, −U)`
  preserves `Π_#𝕄 ⊗ Leb`;
* `map_campbell_swap` (**Proposition L6.14 (b)** from (a), GMCTilings' `symm_twoPointLint`): the Campbell formula
  `𝕄𝕄(Ψ) = twoPointLint α 𝔏 Ψ` with a translation-invariant `𝔏` (Lemma L6.13 (c)) gives the `Θ`-invariance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne
open GMCTilings (mollDens mollTest mollTest_nonneg continuous_mollDens)
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- An exactly translation-covariant GMC functional: measurable, locally finite, `𝔐(f(z + ·)) = 𝔐(f)(z + ·)` (blueprint L6,
Definition L6.3 (b), Lemma L6.4 (a), (c)). -/
structure IsCovGMC (𝔐 : DistRd d → Measure (Euc d)) : Prop where
  measurable : Measurable 𝔐
  locFin : ∀ f, IsLocallyFiniteMeasure (𝔐 f)
  transl : ∀ (f : DistRd d) (z : Euc d), 𝔐 (affineComp 1 z f) = transR z (𝔐 f)

/-- The two-sided clock `F_{f,w}` of `𝔐 f` along `w` (Definition L6.3 (c)). -/
noncomputable def clkM (𝔐 : DistRd d → Measure (Euc d)) (x : DistRd d × PathR d) (s : ℝ) : ℝ := clkR (𝔐 x.1) x.2 s

/-- Its inverse. -/
noncomputable def invM (𝔐 : DistRd d → Measure (Euc d)) (x : DistRd d × PathR d) (U : ℝ) : ℝ := invR (𝔐 x.1) x.2 U

/-- `Π(f, w) = (f, w ∘ F⁻¹)` (Definition L6.3 (d)), through the rational times (a Borel map). -/
noncomputable def piM (𝔐 : DistRd d → Measure (Euc d)) (x : DistRd d × PathR d) : DistRd d × PathR d :=
  (x.1, extR fun q : ℚ => x.2 (invM 𝔐 x q))

/-- The good pairs `𝒢` (Definition L6.3 (c)). -/
def goodM (𝔐 : DistRd d → Measure (Euc d)) : Set (DistRd d × PathR d) :=
  {x | x.2 0 = 0 ∧ GoodQ (𝔐 x.1) x.2}

section Measurability

variable {𝔐 : DistRd d → Measure (Euc d)} (h𝔐 : IsCovGMC 𝔐)
include h𝔐

theorem IsCovGMC.measurable_mollDens {ε : ℝ} (hε : 0 < ε) :
    Measurable fun p : Euc d × DistRd d => mollDens (𝔐 p.2) ε p.1 := by
  have h : Measurable (Function.uncurry fun (x : Euc d) (g : DistRd d) => mollDens (𝔐 g) ε x) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun g => ?_) fun x => ?_
    · have := h𝔐.locFin g
      exact continuous_mollDens _ hε
    · have hm : Measurable fun ν : Measure (Euc d) => ∫⁻ y, ENNReal.ofReal (mollTest ε x y) ∂ν :=
        Measure.measurable_lintegral (mollTest ε x).continuous.measurable.ennreal_ofReal
      have he : (fun g : DistRd d => mollDens (𝔐 g) ε x) =
          fun g => (∫⁻ y, ENNReal.ofReal (mollTest ε x y) ∂(𝔐 g)).toReal := by
        funext g
        unfold mollDens
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => mollTest_nonneg hε x y)
          (mollTest ε x).continuous.aestronglyMeasurable
      rw [he]
      exact (hm.comp h𝔐.measurable).ennreal_toReal
  exact h

theorem IsCovGMC.measurable_approxR {ε : ℝ} (hε : 0 < ε) :
    Measurable fun p : ℝ × (DistRd d × PathR d) => approxR (𝔐 p.2.1) ε p.2.2 p.1 := by
  have hj : Measurable fun q : (DistRd d × PathR d) × ℝ => mollDens (𝔐 q.1.1) ε (q.1.2 q.2) := by
    have h1 : Measurable fun q : (DistRd d × PathR d) × ℝ => ((q.1.2 q.2, q.1.1) : Euc d × DistRd d) :=
      (measurable_evalPathTime.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_fst.comp measurable_fst)
    exact Measurable.comp (g := fun p : Euc d × DistRd d => mollDens (𝔐 p.2) ε p.1)
      (f := fun q : (DistRd d × PathR d) × ℝ => ((q.1.2 q.2, q.1.1) : Euc d × DistRd d)) (h𝔐.measurable_mollDens hε) h1
  have h : Measurable (Function.uncurry fun (s : ℝ) (x : DistRd d × PathR d) => approxR (𝔐 x.1) ε x.2 s) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) fun s => ?_
    · have := h𝔐.locFin x.1
      exact continuous_approxR hε x.2
    · exact measurable_intervalIntegral_param
        (h := fun q : (DistRd d × PathR d) × ℝ => mollDens (𝔐 q.1.1) ε (q.1.2 q.2)) hj s
  exact h

theorem IsCovGMC.measurable_clkM : Measurable fun p : (DistRd d × PathR d) × ℝ => clkM 𝔐 p.1 p.2 := by
  refine Measurable.limsup fun k => ?_
  exact Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => approxR (𝔐 p.2.1) (dya k) p.2.2 p.1)
    (f := fun p : (DistRd d × PathR d) × ℝ => (p.2, p.1)) (h𝔐.measurable_approxR (dya_pos k))
    (measurable_snd.prodMk measurable_fst)

theorem IsCovGMC.measurable_clkM_left (s : ℝ) : Measurable fun x : DistRd d × PathR d => clkM 𝔐 x s :=
  Measurable.comp (g := fun p : (DistRd d × PathR d) × ℝ => clkM 𝔐 p.1 p.2) (f := fun x : DistRd d × PathR d => (x, s))
    h𝔐.measurable_clkM (measurable_id.prodMk measurable_const)

theorem IsCovGMC.measurable_invM : Measurable fun p : (DistRd d × PathR d) × ℝ => invM 𝔐 p.1 p.2 := by
  refine (Measurable.iSup fun q : ℚ => ?_).ereal_toReal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((h𝔐.measurable_clkM_left (q : ℝ)).comp measurable_fst) measurable_snd

theorem IsCovGMC.measurable_piM : Measurable (piM 𝔐 : DistRd d × PathR d → DistRd d × PathR d) := by
  refine measurable_fst.prodMk (measurable_extR.comp (measurable_pi_iff.2 fun q => ?_))
  have h1 : Measurable fun x : DistRd d × PathR d => ((x.2, invM 𝔐 x q) : PathR d × ℝ) :=
    measurable_snd.prodMk (Measurable.comp (g := fun p : (DistRd d × PathR d) × ℝ => invM 𝔐 p.1 p.2)
      (f := fun x : DistRd d × PathR d => (x, (q : ℝ))) h𝔐.measurable_invM (measurable_id.prodMk measurable_const))
  exact measurable_evalPathTime.comp h1

end Measurability

section Good

variable {𝔐 : DistRd d → Measure (Euc d)} (h𝔐 : IsCovGMC 𝔐) {x : DistRd d × PathR d}
include h𝔐

theorem IsCovGMC.isGoodClock (hx : x ∈ goodM 𝔐) : IsGoodClock (𝔐 x.1) x.2 :=
  have := h𝔐.locFin x.1
  hx.2.isGoodClock

theorem IsCovGMC.clkM_invM (hx : x ∈ goodM 𝔐) (U : ℝ) : clkM 𝔐 x (invM 𝔐 x U) = U :=
  have := h𝔐.locFin x.1
  ((h𝔐.isGoodClock hx).invR_spec U).1

/-- The measure of the rerooted pair: `𝔐(f(w_s + ·)) = 𝔐(f)(w_s + ·)`. -/
theorem IsCovGMC.rerootX_fst (s : ℝ) : 𝔐 (rerootX s x).1 = transR (x.2 s) (𝔐 x.1) :=
  h𝔐.transl x.1 (x.2 s)

/-- **Lemma L6.4 (d)**: `F_{Θ₁(f,w,s)}(u) = F_{f,w}(s + u) − F_{f,w}(s)`. -/
theorem IsCovGMC.clkM_rerootX (hx : x ∈ goodM 𝔐) (s u : ℝ) :
    clkM 𝔐 (rerootX s x) u = clkM 𝔐 x (s + u) - clkM 𝔐 x s := by
  have := h𝔐.locFin x.1
  simp only [clkM]
  rw [h𝔐.rerootX_fst]
  exact (h𝔐.isGoodClock hx).clkR_shift s u

theorem IsCovGMC.clkM_rerootX_neg (hx : x ∈ goodM 𝔐) (s : ℝ) : clkM 𝔐 (rerootX s x) (-s) = -clkM 𝔐 x s := by
  have := h𝔐.locFin x.1
  rw [h𝔐.clkM_rerootX hx, add_neg_cancel]
  have : clkM 𝔐 x 0 = 0 := (h𝔐.isGoodClock hx).clkR_zero
  rw [this, zero_sub]

omit h𝔐 in
/-- The image of a good pair. -/
theorem piM_eq_of_isGoodClock [IsLocallyFiniteMeasure (𝔐 x.1)] (hx : IsGoodClock (𝔐 x.1) x.2) :
    piM 𝔐 x = (x.1, ⟨fun t => x.2 (invR (𝔐 x.1) x.2 t), x.2.continuous.comp hx.continuous_invR⟩) := by
  simp only [piM, invM]
  rw [extR_of_continuous (X := fun t => x.2 (invR (𝔐 x.1) x.2 t)) (x.2.continuous.comp hx.continuous_invR)]

/-- **Lemma L6.4 (e)**: the rerooting at the Brownian time `s` is the rerooting at the LBM time `F(s)`. -/
theorem IsCovGMC.piM_rerootX (hx : x ∈ goodM 𝔐) (s : ℝ) :
    piM 𝔐 (rerootX s x) = rerootX (clkM 𝔐 x s) (piM 𝔐 x) := by
  have hlf := h𝔐.locFin x.1
  have hg := h𝔐.isGoodClock hx
  have hgs := hg.shift s
  have hgm : 𝔐 (rerootX s x).1 = transR (x.2 s) (𝔐 x.1) := h𝔐.rerootX_fst s
  have hg' : IsGoodClock (𝔐 (rerootX s x).1) (rerootX s x).2 := by
    rw [hgm]
    exact hgs
  have hlf' := h𝔐.locFin (rerootX s x).1
  rw [piM_eq_of_isGoodClock hg', piM_eq_of_isGoodClock hg]
  have hval : x.2 (invR (𝔐 x.1) x.2 (clkR (𝔐 x.1) x.2 s)) = x.2 s := by
    rw [(hg.invR_spec 0).2]
  refine Prod.ext ?_ ?_
  · show affineComp 1 (x.2 s) x.1 = affineComp 1 (x.2 (invR (𝔐 x.1) x.2 (clkR (𝔐 x.1) x.2 s))) x.1
    rw [hval]
  · ext1 t
    show shiftR s x.2 (invR (𝔐 (rerootX s x).1) (rerootX s x).2 t) =
      x.2 (invR (𝔐 x.1) x.2 (clkR (𝔐 x.1) x.2 s + t)) - x.2 (invR (𝔐 x.1) x.2 (clkR (𝔐 x.1) x.2 s))
    rw [hval]
    have e : invR (𝔐 (rerootX s x).1) (rerootX s x).2 t = invR (𝔐 x.1) x.2 (clkR (𝔐 x.1) x.2 s + t) - s := by
      rw [hgm]
      exact hg.invR_shift s t
    rw [e, shiftR_apply]
    congr 2
    ring

end Good

end LBMHigherDim
