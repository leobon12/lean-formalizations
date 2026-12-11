import MinkowskiContent.Positivity.ProfChar
import MinkowskiContent.Cube.Scaling

/-!
# Strict positivity (packet MA-7): a deterministic descendant and its scaling (blueprint A §A13.8 (e)–(f))

* (f), deterministic (`fcount_affine_eq_of`, `psiC_affine_eq_of`): under MA-6's Weyl/affine relations
  (`D₁ = e^{ξf}·D₀`, `D₀(r·+x) = c_Q D_k`, `D₂ = e^{ξg}·D_k`, `f(r z + x) = c₀ + g(z)` on the profile ball), the
  free-core counts and characteristics of `x + r C` equal those of `C` at the radius `ε/(c_Q e^{ξc₀})` (locality (a) of
  the free core and MA-2's affine transport);
* (f), probabilistic (`ae_psiC_eq`): for fixed `t ≥ 0`, `x`, a.s., for every `v`,
  `ψ_{e^{ξv}}(x + e^{-t}[0,1]^d; D_X) = ψ_{e^{ξ(v + Qt − X_t(x))}}([0,1]^d; D_{X'_{t,x} + g_{t,x}})`;
* (e) (`exists_desc_pos`): some descendant `C*` of `[0,1]^d` has `P ⊗ Leb{(ω, v) : ψ_{e^{ξv}}(C*; D_X) > 0} > 0`
  (the free core of `[0,1]^d` is nonempty for small radii, telescope (d), cores of small cubes are empty, countably
  many descendants);
* (e)+(f) (`lintegral_volume_psiC_pos`): `∫ Leb{w : ψ_{e^{ξw}}([0,1]^d; D_{X'_{t*,x*} + g_{t*,x*}}) > 0} dP > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Positivity

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube)
open MinkowskiContent.Coarse (freeCore freeCoreNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall extendP extendP_apply prof)
open MinkowskiContent.Cube (UIdx ucorner uside profR profR_pos IsGoodField)
open MinkowskiContent.Field (fieldX fineX fineShift coarseC)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## (f) The deterministic scaling identity for free cores -/

section Det

variable {ξ : ℝ} {D₀ D₁ Dk D₂ : ContMetric d} {f g : C(Rd d, ℝ)} {r cQ c₀ : ℝ}

theorem fcount_affine_eq_of (hr : 0 < r) (x : Rd d) (hcQ : 0 < cQ)
    (hW₁ : ∀ y z, ENNReal.ofReal (D₁.1 (y, z)) = weylScale ξ f D₀ y z)
    (hA : D₀.affine r hr.ne' x = Dk.smul cQ hcQ)
    (hW₂ : ∀ y z, ENNReal.ofReal (D₂.1 (y, z)) = weylScale ξ g Dk y z)
    (hL₁ : D₁.IsLength) (hL₂ : D₂.IsLength)
    {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hfg : ∀ z ∈ tripleCube a s, f (r • z + x) = c₀ + g z) (ε : ℝ) :
    fcount D₁ (fun i => r * a i + x i) (r * s) ε = fcount D₂ a s (ε / (cQ * Real.exp (ξ * c₀))) := by
  have e1 : fcount D₁ (fun i => r * a i + x i) (r * s) ε = fcount (D₁.affine r hr.ne' x) a s ε := by
    rw [fcount, fcount, Coarse.freeCoreNum_affine, Cube.image_affine_cube hr]
  rw [e1]
  exact fcount_eq_of_internal_eq_mul (ContMetric.isLength_affine hr.ne' x hL₁) hL₂ hs (by positivity)
    (fun u _ v _ => Cube.internal_affine_eq_of hr x hcQ hW₁ hA hW₂ (Scale.isOpen_tripleCube a s) hfg u v) ε

/-- **(f), deterministic**: `ψ_ε(x + rC₀; D₁) = ψ_{ε/(c_Q e^{ξc₀})}(C₀; D₂)`. -/
theorem psiC_affine_eq_of {m : ℕ} (hm : 0 < m) (hr : 0 < r) (x : Rd d) (hcQ : 0 < cQ)
    (hW₁ : ∀ y z, ENNReal.ofReal (D₁.1 (y, z)) = weylScale ξ f D₀ y z)
    (hA : D₀.affine r hr.ne' x = Dk.smul cQ hcQ)
    (hW₂ : ∀ y z, ENNReal.ofReal (D₂.1 (y, z)) = weylScale ξ g Dk y z)
    (hL₁ : D₁.IsLength) (hL₂ : D₂.IsLength)
    (hfg : ∀ z ∈ ball (0 : Rd d) (profR d), f (r • z + x) = c₀ + g z) (ε : ℝ) :
    psiC D₁ m (fun i => x i) r ε = psiC D₂ m 0 1 (ε / (cQ * Real.exp (ξ * c₀))) := by
  have hpar := fcount_affine_eq_of hr x hcQ hW₁ hA hW₂ hL₁ hL₂ (a := 0) one_pos
    (fun z hz => hfg z (Cube.tripleCube_ucorner_subset hm none hz)) ε
  simp only [Pi.zero_apply, mul_zero, zero_add, mul_one] at hpar
  unfold psiC
  rw [hpar]
  congr 1
  refine Finset.sum_congr rfl fun κ hκ => ?_
  have hch := fcount_affine_eq_of hr x hcQ hW₁ hA hW₂ hL₁ hL₂ (a := descCorner 0 1 m 1 κ) (s := 1 / (m : ℝ) ^ 1)
    (by positivity) (fun z hz => hfg z (Cube.tripleCube_ucorner_subset hm (some ⟨κ, hκ⟩) hz)) ε
  have e1 : (fun i => r * descCorner 0 1 m 1 κ i + x i) = descCorner (fun i => x i) r m 1 κ := by
    funext i; simp only [descCorner, Pi.zero_apply, zero_add]; ring
  have e2 : r * (1 / (m : ℝ) ^ 1) = r / (m : ℝ) ^ 1 := by ring
  rw [e1, e2] at hch
  rw [hch]

end Det

/-! ## (f) The probabilistic scaling identity -/

section Prob

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(f)**: for fixed `t` and `x`, a.s., for every `v`,
`ψ_{e^{ξv}}(x + e^{-t}[0,1]^d; D_X) = ψ_{e^{ξ(v + Qt − X_t(x))}}([0,1]^d; D_{X'_{t,x} + g_{t,x}})`. -/
theorem ae_psiC_eq (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {m : ℕ} (hm : 0 < m) (t : ℝ)
    (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ v : ℝ, psiC (D (fieldX P W ω)) m (fun i => x i) (Real.exp (-t)) (Real.exp (ξ * v)) =
      psiC (D (addFun (fineShift P W t x ω) (extendP profR_pos (prof P W (profR d) t x ω)))) m 0 1
        (Real.exp (ξ * (v + Q * t - bandField P W t x ω))) := by
  have := hW.isProbabilityMeasure
  filter_upwards [Field.ae_weylScale_fineX hD hW t, Field.ae_affine_fineX_eq hD hW t x,
    Cube.ae_isGoodField hD P (Field.isLGFPlusCont_fineShift hW t x), Field.ae_isLength_fieldX hD hW]
    with ω hW₁ hA hgood hlen v
  have hW₁' : ∀ y z, ENNReal.ofReal ((D (fieldX P W ω)).1 (y, z)) =
      weylScale ξ (coarseC P W t ω) (D (fineX P W t ω)) y z := fun y z => by
    have := hW₁ 0 y z
    rw [add_zero, addFun_zero] at this
    exact this.symm
  have hW₂ : ∀ y z, ENNReal.ofReal ((D (addFun (fineShift P W t x ω) (extendP profR_pos
      (prof P W (profR d) t x ω)))).1 (y, z)) = weylScale ξ (extendP profR_pos (prof P W (profR d) t x ω))
        (D (fineShift P W t x ω)) y z := fun y z => (hgood.weyl _ y z).symm
  have hfg : ∀ z ∈ ball (0 : Rd d) (profR d), coarseC P W t ω (Real.exp (-t) • z + x) =
      bandField P W t x ω + extendP profR_pos (prof P W (profR d) t x ω) z := fun z hz => by
    have e := extendP_apply profR_pos (prof P W (profR d) t x ω) ⟨z, ball_subset_closedBall hz⟩
    simp only at e
    rw [e, Field.coarseC_apply, Profile.prof_apply, add_comm (Real.exp (-t) • z) x]
    ring
  rw [psiC_affine_eq_of hm (Real.exp_pos (-t)) x (Real.exp_pos _) hW₁' hA hW₂ hlen (hgood.length _) hfg]
  congr 1
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

end Prob

/-! ## (e) A descendant with positive free-core characteristic -/

/-- The centre of `[0,1]^d`. -/
def ctr (d : ℕ) : Rd d := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)

theorem ctr_mem_openCube : ctr d ∈ openCube 0 1 := fun i => by
  simp only [ctr, Pi.zero_apply, zero_add]
  constructor <;> norm_num

theorem infEDist_ctr_pos (D : ContMetric d) : 0 < Metric.infEDist (D.pt (ctr d)) (D.pt '' frontier (cube 0 1)) := by
  have hcl : IsClosed (D.pt '' frontier (cube (0 : Fin d → ℝ) 1)) :=
    (D.isCompact_image_pt ((Scale.isCompact_cube 0 1).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (isClosed_cube 0 1).closure_subset))).isClosed
  rw [Metric.infEDist_pos_iff_notMem_closure, hcl.closure_eq]
  rintro ⟨y, hy, hyc⟩
  have hyc' : y = ctr d := D.pt_injective hyc
  rw [frontier_cube_eq] at hy
  exact hy.2 (hyc' ▸ ctr_mem_openCube)

theorem desc_subset (m n : ℕ) {κ : Fin d → ℕ} (hκ : κ ∈ descIdx d m n) :
    cube (descCorner 0 1 m n κ) (1 / (m : ℝ) ^ n) ⊆ cube 0 1 :=
  Scale.subcube_subset (a := 0) zero_le_one (k := κ) (Scale.mem_gen.2 (Cube.mem_descIdx.1 hκ))

theorem measurable_fcount_comp {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ContMetric d} (hG : Measurable G)
    (ξ : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    Measurable fun q : Ω × ℝ => (fcount (G q.1) a s (Real.exp (ξ * q.2)) : ℝ≥0∞) :=
  (measurable_fcount_exp ξ a s).comp (f := fun q : Ω × ℝ => (G q.1, q.2)) ((hG.comp measurable_fst).prodMk
    measurable_snd)

theorem measurable_psiC_comp {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ContMetric d} (hG : Measurable G)
    (ξ : ℝ) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) :
    Measurable fun q : Ω × ℝ => psiC (G q.1) m a s (Real.exp (ξ * q.2)) :=
  (measurable_fcount_comp hG ξ a s).sub (Finset.measurable_sum _ fun _ _ => measurable_fcount_comp hG ξ _ _)

/-- **(e), deterministic**: if the free core of `[0,1]^d` is nonempty at radius `ε > 0`, some descendant has
`ψ_ε > 0`. -/
theorem exists_psiC_pos [NeZero d] {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hne : (freeCore D ε (cube 0 1)).Nonempty) :
    ∃ n : ℕ, ∃ κ ∈ descIdx d m n, 0 < psiC D m (descCorner 0 1 m n κ) (1 / (m : ℝ) ^ n) ε := by
  have hm0 : 0 < m := by omega
  obtain ⟨x, hx⟩ := hne
  have h1 : (1 : ℝ≥0∞) ≤ fcount D 0 1 ε := by exact_mod_cast one_le_fcount_of_mem hx
  obtain ⟨s₀, hs₀, hvan⟩ := exists_fcount_eq_zero D (Scale.isCompact_cube (0 : Fin d → ℝ) 1) hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / (m : ℝ) ^ N ≤ s₀ := by
    have ht := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (by omega : 1 < m) : (1 : ℝ) < m)) (a := (1 : ℝ))
    obtain ⟨N, hN⟩ := (ht.eventually (Iic_mem_nhds hs₀)).exists
    exact ⟨N, hN⟩
  have htel := fcount_eq_sum_psiC hD hm0 (0 : Fin d → ℝ) one_pos ε N
  have hz : ∑ κ ∈ descIdx d m N, (fcount D (descCorner 0 1 m N κ) (1 / (m : ℝ) ^ N) ε : ℝ≥0∞) = 0 :=
    Finset.sum_eq_zero fun κ hκ => by rw [hvan _ _ hN (desc_subset m N hκ)]; simp
  rw [hz, add_zero] at htel
  by_contra hno
  push Not at hno
  have : ∑ n ∈ Finset.range N, ∑ κ ∈ descIdx d m n, psiC D m (descCorner 0 1 m n κ) (1 / (m : ℝ) ^ n) ε = 0 :=
    Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun κ hκ => le_antisymm (hno n κ hκ) zero_le
  rw [this] at htel
  rw [htel] at h1
  exact absurd h1 (by norm_num)

section Exist

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(e)**: some descendant `C*` of `[0,1]^d` has `P ⊗ Leb{(ω, v) : ψ_{e^{ξv}}(C*; D_X(ω)) > 0} > 0`. -/
theorem exists_desc_pos (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (hξ : 0 < ξ) {m : ℕ}
    (hm : 2 ≤ m) :
    ∃ (n : ℕ) (κ : Fin d → ℕ), κ ∈ descIdx d m n ∧
      0 < (P.prod volume) {q : Ω × ℝ | 0 < psiC (D (fieldX P W q.1)) m (descCorner 0 1 m n κ)
        (1 / (m : ℝ) ^ n) (Real.exp (ξ * q.2))} := by
  have := hW.isProbabilityMeasure
  have hG : Measurable fun ω => D (fieldX P W ω) := hD.measurable.comp (Field.measurable_fieldX hW)
  set A : ℕ → (Fin d → ℕ) → Set (Ω × ℝ) := fun n κ => {q : Ω × ℝ | 0 < psiC (D (fieldX P W q.1)) m
    (descCorner 0 1 m n κ) (1 / (m : ℝ) ^ n) (Real.exp (ξ * q.2))}
  have hA : ∀ n κ, MeasurableSet (A n κ) := fun n κ =>
    measurableSet_lt measurable_const (measurable_psiC_comp hG ξ m _ _)
  set U : Set (Ω × ℝ) := ⋃ n : ℕ, ⋃ κ : descIdx d m n, A n κ
  have hU : MeasurableSet U := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun κ => hA n κ
  by_contra hno
  push Not at hno
  have hnull : ∀ n (κ : descIdx d m n), (P.prod volume) (A n κ) = 0 := fun n κ =>
    le_antisymm ((hno n κ κ.2)) zero_le
  have hU0 : (P.prod volume) U = 0 := measure_iUnion_null fun n => measure_iUnion_null fun κ => hnull n κ
  rw [Measure.prod_apply hU] at hU0
  have hsl := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hU)).1 hU0
  have hpos : ∀ᵐ ω ∂P, 0 < volume (Prod.mk ω ⁻¹' U) := by
    filter_upwards [Field.ae_isLength_fieldX hD hW] with ω hlen
    set I := Metric.infEDist ((D (fieldX P W ω)).pt (ctr d)) ((D (fieldX P W ω)).pt '' frontier (cube 0 1))
    have hI : 0 < I := infEDist_ctr_pos _
    -- radii below `I` are in the slice
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, ENNReal.ofReal (Real.exp (ξ * v₀)) < I := by
      rcases eq_or_ne I ⊤ with hItop | hItop
      · exact ⟨0, by rw [hItop]; exact ENNReal.ofReal_lt_top⟩
      · have hIr : 0 < I.toReal := ENNReal.toReal_pos hI.ne' hItop
        refine ⟨Real.log (I.toReal / 2) / ξ, ?_⟩
        rw [mul_div_cancel₀ _ hξ.ne', Real.exp_log (by positivity)]
        have h2 : I.toReal / 2 < I.toReal := by linarith
        calc ENNReal.ofReal (I.toReal / 2) < ENNReal.ofReal I.toReal := (ENNReal.ofReal_lt_ofReal_iff hIr).2 h2
          _ = I := ENNReal.ofReal_toReal hItop
    have hsub : Iio v₀ ⊆ Prod.mk ω ⁻¹' U := by
      intro v hv
      have hlt : ENNReal.ofReal (Real.exp (ξ * v)) < I :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.le hξ.le))) hv₀
      have hne : (freeCore (D (fieldX P W ω)) (Real.exp (ξ * v)) (cube 0 1)).Nonempty :=
        ⟨ctr d, openCube_subset_cube 0 1 ctr_mem_openCube, hlt⟩
      obtain ⟨n, κ, hκ, hpos⟩ := exists_psiC_pos hlen hm (Real.exp_pos _) hne
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨κ, hκ⟩, hpos⟩⟩
    calc (0 : ℝ≥0∞) < volume (Iio v₀) := by rw [Real.volume_Iio]; exact ENNReal.zero_lt_top
      _ ≤ volume (Prod.mk ω ⁻¹' U) := measure_mono hsub
  obtain ⟨ω, hω1, hω2⟩ := (hpos.and hsl).exists
  exact absurd hω2 hω1.ne'

/-- **(e) + (f)**: for some `t ≥ 0` and `x`,
`∫ Leb{w : ψ_{e^{ξw}}([0,1]^d; D_{X'_{t,x} + g_{t,x}}) > 0} dP > 0`. -/
theorem exists_lintegral_volume_psiC_pos (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (hξ : 0 < ξ)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x : Rd d, 0 < ∫⁻ ω, volume {w : ℝ | 0 < psiC (D (addFun (fineShift P W t x ω)
      (extendP profR_pos (prof P W (profR d) t x ω)))) m 0 1 (Real.exp (ξ * w))} ∂P := by
  have := hW.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  obtain ⟨n, κ, _hκ, hpos⟩ := exists_desc_pos hD hW hξ hm
  set t : ℝ := n * Real.log m
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm0))
  have hrt : Real.exp (-t) = 1 / (m : ℝ) ^ n := by
    rw [show -t = -(n * Real.log m) from rfl, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity),
      one_div]
  set x : Rd d := WithLp.toLp 2 (descCorner 0 1 m n κ)
  have hx : (fun i => x i) = descCorner 0 1 m n κ := rfl
  refine ⟨t, ht, x, ?_⟩
  have hG : Measurable fun ω => D (fieldX P W ω) := hD.measurable.comp (Field.measurable_fieldX hW)
  set B : Set (Ω × ℝ) := {q : Ω × ℝ | 0 < psiC (D (fieldX P W q.1)) m (descCorner 0 1 m n κ)
    (1 / (m : ℝ) ^ n) (Real.exp (ξ * q.2))}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_psiC_comp hG ξ m _ _)
  rw [Measure.prod_apply hB] at hpos
  refine lt_of_lt_of_le hpos (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [ae_psiC_eq hD hW hm0 t x] with ω hω
  have e : Prod.mk ω ⁻¹' B = (fun v => v + (Q * t - bandField P W t x ω)) ⁻¹'
      {w : ℝ | 0 < psiC (D (addFun (fineShift P W t x ω) (extendP profR_pos (prof P W (profR d) t x ω)))) m 0 1
        (Real.exp (ξ * w))} := by
    ext v
    simp only [B, mem_preimage, mem_ofPred_eq]
    rw [← hrt, ← hx, hω v, add_sub_assoc]
  rw [e, measure_preimage_add_right]

end Exist

end MinkowskiContent.Positivity
