import StrongConfluence.ResFib
import StrongConfluence.ResCube
import StrongConfluence.NoiCanon
import StrongConfluence.NoiLaw

/-!
# The fibre rule: the reserved coefficients and the rest of the noise

For orthonormal vectors `e_i`, `i ∈ I` (finite), of the noise space: `Z_i = W(e_i)`, `W^⊥(v) = W(v) - Σ_i ⟨v,e_i⟩ W(e_i)` (`resW`), `R = h - Σ_i Z_i g_i` (`rst`).

* `map_split`: a family of variables `X_t = W(F_t)` a.s. with `F_t ⊥ e_i` is independent of `(Z_i)`, and the `Z_i` are independent standard normal
* `map_rest_coef`: `(R, W^⊥)`, "the rest of the noise", is independent of `(Z_i)_i`
* `coef_field`: for reserved directions with `(3/2) A_* r ≤ 1` (then the field has no additive constant, `Par.bump_Ici_one`) the field `h` of the noise satisfies `Coef`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (ofCont ofCont_apply measurable_distOn_apply measurable_distOn_iff)
open StrongConfluence.Nrm StrongConfluence.Noi
open scoped ENNReal RealInnerProductSpace

namespace StrongConfluence.Res

variable {d : ℕ} {I : Type*} [Fintype I]

/-! ### Independence -/

section Split
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem map_coef (hW : IsWhiteNoise P W) {e : I → WhiteNoiseIndex d} (he : Orthonormal ℝ e) : P.map (fun ω i => W (e i) ω) = Γ I := by
  have := hW.isProbabilityMeasure
  have h1 : iIndepFun (fun i ω => W (e i) ω) P := (hW.hasGaussianLaw_fintype e).iIndepFun_of_covariance_eq_zero fun i j hij => by
    rw [hW.cov_eq]; exact he.2 hij
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hW.measurable (e i)).aemeasurable).1 h1]
  congr 1; funext i
  rw [(hW.hasLaw_single (e i)).map_eq, he.1 i]; simp

/-- **Split of the noise.** -/
theorem map_split (hW : IsWhiteNoise P W) {e : I → WhiteNoiseIndex d} (he : Orthonormal ℝ e) {T : Type*} {F : T → WhiteNoiseIndex d} (hF : ∀ t i, ⟪F t, e i⟫ = 0)
    {X : T → Ω → ℝ} (hm : ∀ t, Measurable (X t)) (hX : ∀ t, X t =ᵐ[P] W (F t)) :
    P.map (fun ω => ((fun t => X t ω), fun i => W (e i) ω)) = (P.map fun ω t => X t ω).prod (Γ I) := by
  have := hW.isProbabilityMeasure
  let S : (T ⊕ I → ℝ) → (T → ℝ) × (I → ℝ) := fun x => (fun t => x (.inl t), fun i => x (.inr i))
  have hS : Measurable S := (measurable_pi_iff.2 fun t => measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun t => measurable_pi_apply _)
  have h1 := hW.map_eq_of_ae_eq hW (Sum.elim F e) (X := Sum.elim X fun i => W (e i)) (X' := fun s => W (Sum.elim F e s))
    (fun s => by rcases s with t | i; exacts [hm t, hW.measurable _]) (fun s => hW.measurable _) (fun s => by rcases s with t | i; exacts [hX t, EventuallyEq.rfl]) fun s => EventuallyEq.rfl
  have h2 := congrArg (Measure.map S) h1
  rw [Measure.map_map hS (measurable_pi_iff.2 fun s => by rcases s with t | i; exacts [hm t, hW.measurable _]), Measure.map_map hS (measurable_pi_iff.2 fun s => hW.measurable _)] at h2
  have h3 : P.map (fun ω t => X t ω) = P.map fun ω t => W (F t) ω := hW.map_eq_of_ae_eq hW F hm (fun t => hW.measurable _) hX fun t => EventuallyEq.rfl
  have hG : IsGaussianProcess (Sum.elim (fun t => W (F t)) fun i => W (e i)) P := by
    have := hW.isGaussianProcess_comp (Sum.elim F e)
    convert this using 1
    funext s; rcases s with t | i <;> rfl
  have h4 : IndepFun (fun ω t => W (F t) ω) (fun ω i => W (e i) ω) P :=
    hG.indepFun_of_covariance_eq_zero (fun t => (hW.measurable _).aemeasurable) (fun i => (hW.measurable _).aemeasurable) fun t i => by rw [hW.cov_eq]; exact hF t i
  have h5 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_iff.2 fun t => hW.measurable (F t)).aemeasurable (measurable_pi_iff.2 fun i => hW.measurable (e i)).aemeasurable).1 h4
  rw [map_coef hW he, ← h3] at h5
  exact h2.trans h5

/-- a random element whose events are events of the family `X` -/
theorem map_split_of (hW : IsWhiteNoise P W) {e : I → WhiteNoiseIndex d} (he : Orthonormal ℝ e) {T : Type*} {F : T → WhiteNoiseIndex d} (hF : ∀ t i, ⟪F t, e i⟫ = 0)
    {X : T → Ω → ℝ} (hm : ∀ t, Measurable (X t)) (hX : ∀ t, X t =ᵐ[P] W (F t)) {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hYm : Measurable Y)
    (hY : Measurable[MeasurableSpace.comap (fun ω t => X t ω) MeasurableSpace.pi] Y) :
    P.map (fun ω => (Y ω, fun i => W (e i) ω)) = (P.map Y).prod (Γ I) := by
  have := hW.isProbabilityMeasure
  have hmX : Measurable fun ω t => X t ω := measurable_pi_iff.2 hm
  have hmZ : Measurable fun ω i => W (e i) ω := measurable_pi_iff.2 fun i => hW.measurable (e i)
  have h1 : IndepFun (fun ω t => X t ω) (fun ω i => W (e i) ω) P := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmZ.aemeasurable).2 (by rw [map_split hW he hF hm hX, map_coef hW he])
  have h2 : IndepFun Y (fun ω i => W (e i) ω) P := by
    rw [IndepFun_iff_Indep] at h1 ⊢
    exact indep_of_indep_of_le_left h1 hY.comap_le
  rw [(indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hmZ.aemeasurable).1 h2, map_coef hW he]

/-- `W^⊥(v) = W(v) - Σ_i ⟨v,e_i⟩ W(e_i)` -/
def resW (W : WhiteNoiseIndex d → Ω → ℝ) (e : I → WhiteNoiseIndex d) (ω : Ω) (v : WhiteNoiseIndex d) : ℝ := W v ω - ∑ i, ⟪v, e i⟫ * W (e i) ω

/-- the projection to the orthogonal complement -/
def prp (e : I → WhiteNoiseIndex d) (v : WhiteNoiseIndex d) : WhiteNoiseIndex d := v - ∑ i, ⟪v, e i⟫ • e i

theorem inner_prp {e : I → WhiteNoiseIndex d} (he : Orthonormal ℝ e) (v : WhiteNoiseIndex d) (i : I) : ⟪prp e v, e i⟫ = 0 := by
  classical
  rw [prp, inner_sub_left, sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he.1 i]; simp
  · intro j _ hj; rw [real_inner_smul_left, he.2 hj, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem resW_ae (hW : IsWhiteNoise P W) (e : I → WhiteNoiseIndex d) (v : WhiteNoiseIndex d) : (fun ω => resW W e ω v) =ᵐ[P] W (prp e v) := by
  filter_upwards [hW.sub_ae v (∑ i, ⟪v, e i⟫ • e i), hW.sum_smul_ae e fun i => ⟪v, e i⟫] with ω h1 h2
  rw [prp, h1, h2, resW]

theorem measurable_resW (hW : IsWhiteNoise P W) (e : I → WhiteNoiseIndex d) : Measurable (resW W e) :=
  measurable_pi_iff.2 fun v => (hW.measurable v).sub (Finset.measurable_fun_sum _ fun i _ => (hW.measurable (e i)).const_mul _)

end Split

/-! ### The field -/

variable [NeZero d] {K : NoiseKernel d}

/-- the pairing of the vector of `(h,φ)` with `u`: the field of `u` without a constant, tested with `φ` -/
theorem inner_prePinned {u : WhiteNoiseIndex d} {a b R : ℝ} (hu : IsBoxed u a b R) (h1 : bump K (Ici 1) u 0 = 0) (φ : Nrm.Test d) : ⟪prePinnedVector K φ, u⟫ = ∫ x, φ x * fTest K hu x := by
  have hs := canon_shift K u
  let F' : C(Space d, ℝ) := ⟨bump K (Ioi 0) u, (contDiff_bump K hu).continuous⟩
  obtain ⟨ω, h2, h3, h4, h5⟩ := ((shift_field hs hu).and ((hs.ae (field_ae (canon K) φ)).and ((field_ae (canon K) φ).and (hs.noise (prePinnedVector K φ))))).exists
  have h6 : field (canon K) (shiftMap u ω) φ = field (canon K) ω φ + ofCont F' φ := by
    rw [h2, h1, neg_zero, Lfp.addF_zero]; rfl
  change field (canon K) (shiftMap u ω) φ = _ at h3
  change field (canon K) ω φ = _ at h4
  rw [h3, h4, h5, ofCont_apply] at h6
  exact add_left_cancel h6

omit [NeZero d] in
theorem comb_pair (g : I → Nrm.Test d) (r : Dist (Space d)) (t : I → ℝ) (φ : Nrm.Test d) : (addF r (comb g t)) φ = r φ + ∑ i, t i * ∫ x, φ x * g i x := by
  let F : C(Space d, ℝ) := ⟨comb g t, continuous_test _⟩
  change r φ + ofCont F φ = _
  rw [ofCont_apply]; congr 1
  have h1 : (fun x => φ x * F x) = fun x => ∑ i, t i * (φ x * g i x) := funext fun x => by
    change φ x * comb g t x = _
    rw [comb_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ i, Integrable fun x => t i * (φ x * g i x) := fun i =>
    (((continuous_test φ).mul (continuous_test (g i))).integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_right)).const_mul _
  rw [h1, integral_finsetSum _ fun i _ => h2 i]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the rest `h - Σ_i W(e_i) g_i` of the field -/
def rst (S : Setup K P) (e : I → WhiteNoiseIndex d) (g : I → Nrm.Test d) (ω : Ω) : Dist (Space d) := addF (field S ω) (comb g fun i => -S.W (e i) ω)

theorem field_eq_rst (S : Setup K P) (e : I → WhiteNoiseIndex d) (g : I → Nrm.Test d) (ω : Ω) : field S ω = addF (rst S e g ω) (comb g fun i => S.W (e i) ω) := by
  rw [rst, addF_comb_add]
  have h : ((fun i => -S.W (e i) ω) + fun i => S.W (e i) ω) = 0 := funext fun i => neg_add_cancel _
  rw [h, comb_zero, addF_zero_smooth]

theorem measurable_rst (S : Setup K P) (e : I → WhiteNoiseIndex d) (g : I → Nrm.Test d) : Measurable (rst S e g) :=
  (measurable_addF_comb g).comp ((measurable_pi_iff.2 fun i => (S.whiteNoise.measurable (e i)).neg).prodMk (Noi.measurable_field S))

/-- **"The rest of the noise" `(R, W^⊥)` is independent of the reserved coefficients**, which are independent standard normal variables. -/
theorem map_rest_coef (S : Setup K P) {e : I → WhiteNoiseIndex d} (he : Orthonormal ℝ e) {a b L : I → ℝ} (hu : ∀ i, IsBoxed (e i) (a i) (b i) (L i)) (h1 : ∀ i, bump K (Ici 1) (e i) 0 = 0) :
    P.map (fun ω => ((rst S e (fun i => fTest K (hu i)) ω, resW S.W e ω), fun i => S.W (e i) ω)) = (P.map fun ω => (rst S e (fun i => fTest K (hu i)) ω, resW S.W e ω)).prod (Γ I) := by
  set g : I → Nrm.Test d := fun i => fTest K (hu i) with hg
  have hmR := measurable_rst S e g
  have hmW := measurable_resW S.whiteNoise e
  let X : Nrm.Test d ⊕ WhiteNoiseIndex d → Ω → ℝ := Sum.elim (fun φ ω => rst S e g ω φ) fun v ω => resW S.W e ω v
  let F : Nrm.Test d ⊕ WhiteNoiseIndex d → WhiteNoiseIndex d := Sum.elim (fun φ => prp e (prePinnedVector K φ)) (prp e)
  refine map_split_of S.whiteNoise he (F := F) (X := X) (fun t i => ?_) (fun t => ?_) (fun t => ?_) (hmR.prodMk hmW) ?_
  · rcases t with φ | v <;> exact inner_prp he _ i
  · rcases t with φ | v
    · exact (measurable_distOn_apply φ).comp hmR
    · exact (measurable_pi_apply v).comp hmW
  · rcases t with φ | v
    · filter_upwards [resW_ae S.whiteNoise e (prePinnedVector K φ), field_ae S φ] with ω h2 h3
      change rst S e g ω φ = S.W (prp e (prePinnedVector K φ)) ω
      rw [← h2, rst, comb_pair, h3, resW, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_prePinned (hu i) (h1 i)]; ring
    · exact resW_ae S.whiteNoise e v
  · have h2 : ∀ t, Measurable[MeasurableSpace.comap (fun ω t => X t ω) MeasurableSpace.pi] fun ω => X t ω := fun t => (measurable_pi_apply (X := fun _ : Nrm.Test d ⊕ WhiteNoiseIndex d => ℝ) t).comp (comap_measurable fun ω t => X t ω)
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => X t ω) MeasurableSpace.pi
    exact (measurable_distOn_iff.2 fun φ => h2 (.inl φ)).prodMk (measurable_pi_iff.2 fun v => h2 (.inr v))

/-- the field of the noise, with the coefficients of finitely many reserved directions -/
theorem coef_of_boxed (S : Setup K P) {e : I → WhiteNoiseIndex d} (he : Orthonormal ℝ e) {a b L : I → ℝ} (hu : ∀ i, IsBoxed (e i) (a i) (b i) (L i)) (h1 : ∀ i, bump K (Ici 1) (e i) 0 = 0) :
    Coef P (field S) (fun i => fTest K (hu i)) (fun ω i => S.W (e i) ω) (rst S e fun i => fTest K (hu i)) := by
  have := S.whiteNoise.isProbabilityMeasure
  have hmZ : Measurable fun ω i => S.W (e i) ω := measurable_pi_iff.2 fun i => S.whiteNoise.measurable (e i)
  have hmR := measurable_rst S e fun i => fTest K (hu i)
  have hmW := measurable_resW S.whiteNoise e
  refine ⟨isWholeSpaceField S, hmR, hmZ, ?_, Eventually.of_forall fun ω => field_eq_rst S e _ ω⟩
  have h2 := congrArg (Measure.map fun p : (Dist (Space d) × (WhiteNoiseIndex d → ℝ)) × (I → ℝ) => (p.1.1, p.2)) (map_rest_coef S he hu h1)
  rw [Measure.map_map (by fun_prop) ((hmR.prodMk hmW).prodMk hmZ)] at h2
  refine h2.trans ?_
  have h3 := Measure.map_prod_map (P.map fun ω => (rst S e (fun i => fTest K (hu i)) ω, resW S.W e ω)) (Γ I) (f := Prod.fst) (g := id) measurable_fst measurable_id
  rw [Measure.map_id, Measure.map_map measurable_fst (hmR.prodMk hmW)] at h3
  exact h3.symm

/-- **The frame for the reserved family**: `h = R + Σ_{i ∈ J} W(e_i) g_i` for a finite set `J` of labels with small sides. -/
theorem coef_field (S : Setup K P) (Q : Par K) (J : Finset (Idx d)) (hJ : ∀ i ∈ J, 3 / 2 * Q.A * side i.1 ≤ 1) :
    Coef P (field S) (fun i : J => Q.g i) (fun ω (i : J) => S.W (Q.e i) ω) (rst S (fun i : J => Q.e i) fun i : J => Q.g i) :=
  coef_of_boxed S (e := fun i : J => Q.e i) (Q.orthonormal_e.comp _ Subtype.val_injective) (fun i => Q.isBoxed_e i.1) fun i => Q.bump_Ici_one _ (side_pos _) _ (hJ i i.2) 0

end StrongConfluence.Res
