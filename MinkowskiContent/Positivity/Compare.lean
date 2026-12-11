import MinkowskiContent.Positivity.Constant
import MinkowskiContent.Cube.Cubes

/-!
# Strict positivity (packet MA-7): the comparison (blueprint A §A13.8 (m)) and `c_ρ > 0`

On the white-noise space, root cubes `cube z 1` (`z ∈ Z₀ = [0,1]^d`), grid `t_n = n log m` (MA-6's `tgrid 1 m n`),
weights `w_n = wn m 1 0 1 n → w = wlim 1 0 1` (MA-6), radii `e^{−ξ√j}`:

* the a.e. scaling inequality (`ae_ae_psi0_le`): a.s., for every `n`, a.e. `x`, every `j`,
  `ψ₀(Q t_n − X_{t_n}(x) − √j, g_{t_n,x}, Z^F_n(x)) ≤ Ψ̄_j(x + e^{-t_n}[0,1]^d)`,
  `Ψ̄_j(C) = ∫_0^1 ψ_{e^{ξ(w−√j)}}(C; D_X) dw` (`psiBar`);
* the sum comparison (`tsum_psi0_le`): `Σ_n e^{dt_n} ∫ w_n ψ₀ ≤ ∫_{Z₀} Σ_n Σ_{𝒟_n} Ψ̄_j ≤ ∫_{Z₀} F_{e^{−ξ√j}}(cube z 1)
  ≤ ∫_{Z₀} N̄_{e^{−ξ√j}/v₊}(cube z 1)` (translation averages (13.3), the free-core telescope (d), `F ≤ N ≤ N̄`);
* the limits: B-OCC for `ψ₀` (marks `fineMarkF`, law `markLawF`, `(12.1)–(12.2)` from `profChar_psi0`) on the left,
  MA-6's `ae_tendsto_average` (13.5) on the right, (10.5) and `P(M_X(w) > 0) > 0` (MC-3): `c_ρ > 0` (`cRho_pos`).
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
open MinkowskiContent.Profile (PBall extendP prof ProfChar cPhi profLaw)
open MinkowskiContent.Cube (UIdx ucorner uside profR profR_pos MarkSp IsGoodField IsRadDensity tgrid wn wlim latPt
  scount tcount)
open MinkowskiContent.Field (fieldX fineShift)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## Borel free-core characteristics -/

theorem cube_eq_image (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    cube a s = (fun y : Rd d => s • y + WithLp.toLp 2 a) '' cube 0 1 := by
  rw [Cube.image_affine_cube hs]
  congr 1
  · funext i; simp
  · ring

theorem exists_measurable_psiC {m : ℕ} (hm : 0 < m) :
    ∃ Ψ : ContMetric d × (Fin d → ℝ) × ℝ × ℝ → ℝ≥0∞, Measurable Ψ ∧
      ∀ (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ), 0 < s → psiC D m a s ε = Ψ (D, a, s, ε) := by
  obtain ⟨F, hF, hFeq⟩ := Coarse.measurable_freeCoreNum_affine (d := d) (cube 0 1)
  have hfc : ∀ (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ), 0 < s →
      fcount D a s ε = F (D, WithLp.toLp 2 a, s, ε) := fun D a s ε hs => by
    rw [fcount, cube_eq_image a hs, hFeq D _ s ε hs.ne']
  refine ⟨fun q => (F (q.1, WithLp.toLp 2 q.2.1, q.2.2.1, q.2.2.2) : ℝ≥0∞) - ∑ κ ∈ descIdx d m 1,
    (F (q.1, WithLp.toLp 2 (descCorner q.2.1 q.2.2.1 m 1 κ), q.2.2.1 / (m : ℝ) ^ 1, q.2.2.2) : ℝ≥0∞), ?_, ?_⟩
  · have hF' : Measurable fun q : ContMetric d × Rd d × ℝ × ℝ => (F q : ℝ≥0∞) := measurable_from_top.comp hF
    refine (hF'.comp (measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp measurable_snd.fst).prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))).sub (Finset.measurable_sum _ fun κ _ => ?_)
    have hdesc : Measurable fun q : ContMetric d × (Fin d → ℝ) × ℝ × ℝ => descCorner q.2.1 q.2.2.1 m 1 κ :=
      measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_snd.fst).add
        (measurable_snd.snd.fst.div_const _ |>.mul_const _)
    exact hF'.comp (measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp hdesc).prodMk
      ((measurable_snd.snd.fst.div_const _).prodMk measurable_snd.snd.snd)))
  · intro D a s ε hs
    unfold psiC
    rw [hfc D a s ε hs]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    have : (0 : ℝ) < (m : ℝ) ^ 1 := by positivity
    rw [hfc _ _ _ _ (div_pos hs this)]

/-- `Ψ̄_j(C) = ∫_0^1 ψ_{e^{ξ(w − √j)}}(C) dw`, `C = cube a s`. -/
def psiBar (ξ : ℝ) (m : ℕ) (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ w in Icc (0 : ℝ) 1, psiC D m a s (Real.exp (ξ * (w - Real.sqrt j)))

theorem measurable_psiBar_comp {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ContMetric d} (hG : Measurable G)
    (ξ : ℝ) {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Measurable fun q : Ω × Rd d => psiBar ξ m (G q.1) (fun i => q.2 i) s j := by
  obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_measurable_psiC (d := d) hm
  have hc : Measurable fun x : Rd d => (fun i => x i : Fin d → ℝ) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  have e : (fun q : Ω × Rd d => psiBar ξ m (G q.1) (fun i => q.2 i) s j) = fun q =>
      ∫⁻ w in Icc (0 : ℝ) 1, Ψ (G q.1, (fun i => q.2 i), s, Real.exp (ξ * (w - Real.sqrt j))) := by
    funext q
    unfold psiBar
    exact lintegral_congr fun w => hΨeq _ _ _ _ hs
  rw [e]
  have h : Measurable fun p : (Ω × Rd d) × ℝ => Ψ (G p.1.1, (fun i => p.1.2 i), s,
      Real.exp (ξ * (p.2 - Real.sqrt j))) :=
    hΨ.comp ((hG.comp measurable_fst.fst).prodMk ((hc.comp measurable_fst.snd).prodMk (measurable_const.prodMk
      (Real.measurable_exp.comp (measurable_const.mul (measurable_snd.sub_const _))))))
  exact h.lintegral_prod_right'

/-! ## The a.e. scaling inequality -/

section Scaling

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `Φ_{n,j}(x) = ψ₀(Q t_n − X_{t_n}(x) − √j, g_{t_n,x}, Z^F_n(x))` (`t_n = tgrid 1 m n`). -/
def psiN (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (ξ Q : ℝ) (m : ℕ) (K : ℝ) (n j : ℕ)
    (x : Rd d) (ω : Ω) : ℝ :=
  psi0 m K (Q * tgrid 1 m n - bandField P W (tgrid 1 m n) x ω - Real.sqrt j)
    (prof P W (profR d) (tgrid 1 m n) x ω) (fineMarkF P W D ξ m (-Real.log 1) (Real.log m) n x ω)

omit [NeZero d] in
theorem ofReal_psi0_markMapF_le (hξ : 0 < ξ) {m : ℕ} (hm : 0 < m) {k : DistRd d} (hk : IsGoodField ξ D k)
    (K u : ℝ) (g : C(PBall d (profR d), ℝ)) :
    ENNReal.ofReal (psi0 m K u g (markMapF D ξ m k)) ≤ psiL ξ m (D (addFun k (extendP profR_pos g))) u := by
  rw [psi0_markMapF hξ hm hk]
  split_ifs
  · have hfin : min 1 (psiL ξ m (D (addFun k (extendP profR_pos g))) u) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    rw [ENNReal.ofReal_toReal hfin]
    exact min_le_right _ _
  · rw [ENNReal.ofReal_zero]; exact zero_le

theorem measurable_psiN_uncurry (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {m : ℕ} (hm : 0 < m)
    (K : ℝ) (n j : ℕ) : Measurable fun p : Ω × Rd d => psiN P W D ξ Q m K n j p.2 p.1 := by
  have hmk := isLocalMarks_fineMarkF (Q := Q) (D := D) (ξ := ξ) hD hW hm (t₀ := -Real.log 1)
    (ℓ := Real.log m) (by simp) (Real.log_nonneg (by exact_mod_cast hm))
  have hu : Measurable fun p : Ω × Rd d => Q * tgrid 1 m n - bandField P W (tgrid 1 m n) p.2 p.1 -
      Real.sqrt j :=
    (measurable_const.sub ((Profile.measurable_bandField_uncurry (P := P) (W := W) (tgrid 1 m n)).comp
      (measurable_snd.prodMk measurable_fst))).sub_const _
  have hg : Measurable fun p : Ω × Rd d => prof P W (profR d) (tgrid 1 m n) p.2 p.1 :=
    (Profile.measurable_prof_uncurry (P := P) (W := W) (profR d) (tgrid 1 m n)).comp
      (measurable_snd.prodMk measurable_fst)
  have hZ0 : Measurable fun p : Rd d × Ω => fineMarkF P W D ξ m (-Real.log 1) (Real.log m) n p.1 p.2 := hmk.meas n
  have hZ : Measurable ((fun p : Rd d × Ω => fineMarkF P W D ξ m (-Real.log 1) (Real.log m) n p.1 p.2) ∘
      Prod.swap) := hZ0.comp measurable_swap
  exact (measurable_psi0 m K).comp (hu.prodMk (hg.prodMk hZ))

theorem ae_psiN_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (hξ : 0 < ξ) {m : ℕ} (hm : 0 < m)
    (K : ℝ) (n : ℕ) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, ENNReal.ofReal (psiN P W D ξ Q m K n j x ω) ≤
      psiBar ξ m (D (fieldX P W ω)) (fun i => x i) (1 / (m : ℝ) ^ n) j := by
  have := hW.isProbabilityMeasure
  filter_upwards [ae_psiC_eq hD hW hm (tgrid 1 m n) x,
    Cube.ae_isGoodField hD P (Field.isLGFPlusCont_fineShift hW (tgrid 1 m n) x)] with ω h1 h2 j
  set u := Q * tgrid 1 m n - bandField P W (tgrid 1 m n) x ω - Real.sqrt j
  have h3 := ofReal_psi0_markMapF_le hξ hm h2 K u (prof P W (profR d) (tgrid 1 m n) x ω)
  refine h3.trans (le_of_eq ?_)
  rw [psiL_eq_lintegral hξ.le (h2.length _) hm u]
  unfold psiBar
  refine lintegral_congr fun w => ?_
  rw [← Cube.exp_neg_tgrid one_pos hm n, h1 (w - Real.sqrt j)]
  congr 2
  simp only [u]
  ring

/-- **The a.e. scaling inequality**: a.s., for every `n`, a.e. `x`, every `j`: `Φ_{n,j}(x) ≤ Ψ̄_j(x + e^{-t_n}C₀)`. -/
theorem ae_ae_psiN_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (hξ : 0 < ξ) {m : ℕ} (hm : 0 < m)
    (K : ℝ) : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ j : ℕ,
      ENNReal.ofReal (psiN P W D ξ Q m K n j x ω) ≤
        psiBar ξ m (D (fieldX P W ω)) (fun i => x i) (1 / (m : ℝ) ^ n) j := by
  have := hW.isProbabilityMeasure
  refine ae_all_iff.2 fun n => ?_
  have hG : Measurable fun ω => D (fieldX P W ω) := hD.measurable.comp (Field.measurable_fieldX hW)
  have hmk := isLocalMarks_fineMarkF (Q := Q) (D := D) (ξ := ξ) hD hW hm (t₀ := -Real.log 1)
    (ℓ := Real.log m) (by simp) (Real.log_nonneg (by exact_mod_cast hm))
  let S : Set (Ω × Rd d) := {p | ∀ j : ℕ, ENNReal.ofReal (psiN P W D ξ Q m K n j p.2 p.1) ≤
    psiBar ξ m (D (fieldX P W p.1)) (fun i => p.2 i) (1 / (m : ℝ) ^ n) j}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ (measurable_psiBar_comp hG ξ hm (by positivity) j)
    have hu : Measurable fun p : Ω × Rd d => Q * tgrid 1 m n - bandField P W (tgrid 1 m n) p.2 p.1 -
        Real.sqrt j :=
      (measurable_const.sub ((Profile.measurable_bandField_uncurry (P := P) (W := W) (tgrid 1 m n)).comp
        (measurable_snd.prodMk measurable_fst))).sub_const _
    have hg : Measurable fun p : Ω × Rd d => prof P W (profR d) (tgrid 1 m n) p.2 p.1 :=
      (Profile.measurable_prof_uncurry (P := P) (W := W) (profR d) (tgrid 1 m n)).comp
        (measurable_snd.prodMk measurable_fst)
    have hZ0 : Measurable fun p : Rd d × Ω => fineMarkF P W D ξ m (-Real.log 1) (Real.log m) n p.1 p.2 :=
      hmk.meas n
    have hZ : Measurable ((fun p : Rd d × Ω => fineMarkF P W D ξ m (-Real.log 1) (Real.log m) n p.1 p.2) ∘
        Prod.swap) := hZ0.comp measurable_swap
    exact ENNReal.measurable_ofReal.comp ((measurable_psi0 m K).comp (hu.prodMk (hg.prodMk hZ)))
  have hx : ∀ x : Rd d, ∀ᵐ ω ∂P, (ω, x) ∈ S := fun x => ae_psiN_le hD hW hξ hm K n x
  exact (Measure.ae_ae_comm (p := fun ω x => (ω, x) ∈ S) hS).2 (Eventually.of_forall hx)

end Scaling

/-! ## The sum comparison -/

/-- The free-core telescope as an inequality: `Σ_n Σ_{𝒟_n} ψ_ε ≤ F_ε(root)`. -/
theorem tsum_psiC_le {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) (ε : ℝ) :
    ∑' n, ∑ κ ∈ descIdx d m n, psiC D m (descCorner a s m n κ) (s / m ^ n) ε ≤ fcount D a s ε := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [fcount_eq_sum_psiC hD hm a hs ε N]
  exact le_self_add

/-- `N_{v₊ε}(C; D^{3C}) ≤ N̄_ε(C)` (`ρ` supported in `[v₋, v₊]`). -/
theorem tcount_le_scount {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) (D : ContMetric d) (a : Fin d → ℝ)
    (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : (tcount D a s (vu * ε) : ℝ≥0∞) ≤ scount ρ D a s ε := by
  calc (tcount D a s (vu * ε) : ℝ≥0∞) = ∫⁻ v, ENNReal.ofReal (ρ v) * (tcount D a s (vu * ε) : ℝ≥0∞) :=
        (hρ.lintegral_mul_const_on fun _ _ => rfl).symm
    _ ≤ scount ρ D a s ε := hρ.lintegral_mono_on fun v hv => by
        exact_mod_cast Cube.tcount_anti D a s (mul_le_mul_of_nonneg_right hv.2 hε)

section Sum

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The sum comparison** (fixed `ω`): `Σ_n e^{dt_n} ∫ w_n Φ_{n,j} ≤ ∫_{Z₀} N̄_{e^{−ξ√j}/v₊}(cube z 1) dz`. -/
theorem tsum_psiN_le {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 0 < m) (hξ : 0 ≤ ξ)
    (K : ℝ) {ω : Ω} (hlen : (D (fieldX P W ω)).IsLength)
    (hsc : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ j : ℕ, ENNReal.ofReal (psiN P W D ξ Q m K n j x ω) ≤
      psiBar ξ m (D (fieldX P W ω)) (fun i => x i) (1 / (m : ℝ) ^ n) j) (j : ℕ) :
    ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log 1 + n * Real.log m)) * wn m 1 0 1 n x *
        psiN P W D ξ Q m K n j x ω) ≤
      ∫⁻ z in cube 0 1, scount ρ (D (fieldX P W ω)) (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j)) / vu) := by
  set D₀ := D (fieldX P W ω)
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  have hc : Measurable fun x : Rd d => (fun i => x i : Fin d → ℝ) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  -- measurability of `Ψ̄` in the position
  have hPm : ∀ n : ℕ, Measurable fun x : Rd d => psiBar ξ m D₀ (fun i => x i) (1 / (m : ℝ) ^ n) j := fun n =>
    (measurable_psiBar_comp (G := fun _ : Unit => D₀) measurable_const ξ hm (by positivity) j).comp
      (f := fun x : Rd d => ((), x)) (measurable_const.prodMk measurable_id)
  -- step 1: pointwise in `n`
  have hstep : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log 1 + n * Real.log m)) * wn m 1 0 1 n x *
      psiN P W D ξ Q m K n j x ω) ≤ ∫⁻ (z : Rd d) in cube 0 1, ∑ κ ∈ descIdx d m n,
        psiBar ξ m D₀ (fun i => (z + latPt (1 / (m : ℝ) ^ n) κ) i) (1 / (m : ℝ) ^ n) j := by
    intro n
    rw [Cube.lintegral_sum_desc_eq 0 1 (1 / (m : ℝ) ^ n) (descIdx d m n) (hPm n)]
    refine lintegral_mono_ae ((hsc n).mono fun x hx => ?_)
    have hw0 := Cube.wn_nonneg m zero_le_one (0 : Fin d → ℝ) 1 n x
    have hnn : ∀ κ ∈ descIdx d m n, 0 ≤ (cube (0 : Fin d → ℝ) 1).indicator (1 : Rd d → ℝ)
        (x - latPt (1 / (m : ℝ) ^ n) κ) := fun κ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have e : ∑ κ ∈ descIdx d m n, (cube (0 : Fin d → ℝ) 1).indicator (1 : Rd d → ℝ≥0∞)
        (x - latPt (1 / (m : ℝ) ^ n) κ) * psiBar ξ m D₀ (fun i => x i) (1 / (m : ℝ) ^ n) j =
        ENNReal.ofReal (Real.exp (d * (-Real.log 1 + n * Real.log m)) * wn m 1 0 1 n x) *
          psiBar ξ m D₀ (fun i => x i) (1 / (m : ℝ) ^ n) j := by
      rw [← Finset.sum_mul]
      simp only [Cube.indicator_one_ennreal]
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, Cube.sum_indicator_eq_exp_mul_wn hm one_pos]
    rw [e, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hw0)]
    gcongr
    exact hx j
  -- step 2: sum over `n`, exchange, telescope
  refine (ENNReal.tsum_le_tsum hstep).trans ?_
  have hmeas_n : ∀ n : ℕ, Measurable fun z : Rd d => ∑ κ ∈ descIdx d m n,
      psiBar ξ m D₀ (fun i => (z + latPt (1 / (m : ℝ) ^ n) κ) i) (1 / (m : ℝ) ^ n) j := fun n =>
    Finset.measurable_sum _ fun κ _ => (hPm n).comp (measurable_add_const _)
  rw [← lintegral_tsum fun n => (hmeas_n n).aemeasurable]
  refine lintegral_mono fun z => ?_
  -- for fixed `z`: `Σ_n Σ_κ Ψ̄ ≤ F_{e^{−ξ√j}}(cube z 1) ≤ N_{e^{−ξ√j}} ≤ N̄`
  have hψm : ∀ (a : Fin d → ℝ) (s : ℝ), Measurable fun w : ℝ => psiC D₀ m a s (Real.exp (ξ * (w - Real.sqrt j))) :=
    fun a s => (measurable_psiC_comp (G := fun _ : Unit => D₀) measurable_const ξ m a s).comp
      (f := fun w : ℝ => ((), w - Real.sqrt j)) (measurable_const.prodMk (measurable_id.sub_const _))
  have e1 : ∑' n, ∑ κ ∈ descIdx d m n, psiBar ξ m D₀ (fun i => (z + latPt (1 / (m : ℝ) ^ n) κ) i)
      (1 / (m : ℝ) ^ n) j = ∫⁻ w in Icc (0 : ℝ) 1, ∑' n, ∑ κ ∈ descIdx d m n,
        psiC D₀ m (descCorner (fun i => z i) 1 m n κ) (1 / (m : ℝ) ^ n) (Real.exp (ξ * (w - Real.sqrt j))) := by
    rw [lintegral_tsum fun n => (Finset.measurable_sum _ fun κ _ => hψm _ _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_finsetSum _ fun κ _ => hψm _ _]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [psiBar, ← Cube.descCorner_eq_latPt]
  rw [e1]
  calc ∫⁻ w in Icc (0 : ℝ) 1, ∑' n, ∑ κ ∈ descIdx d m n,
        psiC D₀ m (descCorner (fun i => z i) 1 m n κ) (1 / (m : ℝ) ^ n) (Real.exp (ξ * (w - Real.sqrt j)))
      ≤ ∫⁻ _w in Icc (0 : ℝ) 1, (fcount D₀ (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))) : ℝ≥0∞) := by
        refine setLIntegral_mono measurable_const fun w hw => ?_
        refine (tsum_psiC_le hlen hm (fun i => z i) one_pos _).trans ?_
        refine ENat.toENNReal_le.2 (fcount_anti D₀ _ 1 (Real.exp_le_exp.2 ?_))
        nlinarith [hw.1]
    _ = (fcount D₀ (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))) : ℝ≥0∞) := by simp
    _ ≤ (tcount D₀ (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (fcount_le_tcount D₀ _ 1 _)
    _ = (tcount D₀ (fun i => z i) 1 (vu * (Real.exp (-(ξ * Real.sqrt j)) / vu)) : ℝ≥0∞) := by
        rw [mul_div_cancel₀ _ hvu.ne']
    _ ≤ scount ρ D₀ (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j)) / vu) :=
        tcount_le_scount hρ D₀ _ 1 (by positivity)

end Sum

/-! ## `c_ρ > 0` -/

section Final

variable [NeZero d] {ξ Q γ δ : ℝ} {D : DistRd d → ContMetric d}

local notation "stdP" => LQGDimension.ExistAsm.stdP
local notation "stdWN" => ConformalDimension.Field.stdWN

/-- **Strict positivity** (blueprint A §A13.8): `c_ρ > 0` for every smooth probability density `ρ` supported in a
compact subset of `(0, ∞)`, given the interfaces B-OCC and B-TOLL (through MA-6's (13.5)). -/
theorem cRho_pos (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hp : Chaos.IsParam d γ δ Q) {m : ℕ}
    (hm : 2 ≤ m) (hOcc : Cube.BOccStatement d γ δ Q (profR d)) (hToll : Cube.BTollStatement d ξ γ D m)
    {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) : 0 < Cube.cRho ξ γ δ D ρ m := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hγ := hp.γ_pos
  have hδ := hp.δ_pos
  have hm0 : 0 < m := by omega
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  obtain ⟨K, -, hcpos⟩ := exists_cPhi_psi0_pos hd hξ hD hp.sqrt_lt hm hγ.le
  obtain ⟨C, hC, hφ⟩ := profChar_psi0 (K := K) hd hξ hD hp.sqrt_lt (m := m) hm0 hγ.le zero_le_one
  -- B-OCC for `ψ₀`
  have ht₀ : 0 ≤ -Real.log (1 : ℝ) := by simp
  have hℓ : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmk := isLocalMarks_fineMarkF (Q := Q) (D := D) (ξ := ξ) hD hW hm0 ht₀ hℓ.le
  have hKc : IsCompact (cube (0 : Fin d → ℝ) (1 + 1)) := Scale.isCompact_cube _ _
  have hwm := (Cube.continuous_wlim (d := d) 1 0 1).measurable
  have hw1 : ∀ x, |wlim 1 (0 : Fin d → ℝ) 1 x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Cube.wlim_nonneg 1 0 1 x)]; exact Cube.wlim_le_one 1 0 le_rfl x
  have hws1 : ∀ n x, |wn m 1 (0 : Fin d → ℝ) 1 n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (Cube.wn_nonneg m zero_le_one 0 1 n x)]; exact Cube.wn_le_one hm0 zero_le_one le_rfl 0 1 n x
  have hwK : ∀ x ∉ cube (0 : Fin d → ℝ) (1 + 1), wlim 1 0 1 x = 0 := fun x hx => Cube.wlim_eq_zero hx
  have hwsK : ∀ n, ∀ x ∉ cube (0 : Fin d → ℝ) (1 + 1), wn m 1 0 1 n x = 0 := fun n x hx =>
    Cube.wn_eq_zero zero_le_one n hx hm0
  have hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |wn m 1 (0 : Fin d → ℝ) 1 n x - wlim 1 0 1 x| ≤ ε := by
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) * (2 * (1 / (m : ℝ) ^ n))) atTop (𝓝 0) := by
      simpa using ((Cube.tendsto_div_pow_atTop (L := 1) hm).const_mul 2).const_mul (d : ℝ)
    filter_upwards [h0.eventually (Iic_mem_nhds hε)] with n hn x
    exact (Cube.abs_wn_sub_wlim_le hm0 one_pos le_rfl 0 1 n x).trans hn
  have hocc := fun a : ℕ => hOcc hp profR_pos stdP (stdWN d) hW (markLawF D ξ m)
    (fineMarkF stdP (stdWN d) D ξ m (-Real.log 1) (Real.log m)) (profR d + 2) (-Real.log 1) (Real.log m)
    (by linarith [profR_pos (d := d)]) ht₀ hℓ hmk (psi0 m K) 1 (1 / 2) C 2 one_pos (by norm_num) hC (by norm_num)
    (hφ 1 (by norm_num)) (hφ 2 (by norm_num)) ((a : ℝ) + 1) ((a : ℝ) + 1) (by positivity)
    (cube 0 (1 + 1)) hKc (wlim 1 0 1) (wn m 1 0 1) 1 hwm (Cube.measurable_wn m 1 0 1) hw1 hws1 hwK hwsK hconv
  -- the events
  have hcc : HasCompactSupport (wlim (d := d) 1 0 1) := HasCompactSupport.intro hKc hwK
  have htsK : tsupport (wlim (d := d) 1 0 1) ⊆ cube 0 (1 + 1) :=
    closure_minimal (Function.support_subset_iff'.2 hwK) hKc.isClosed
  have E1 := (hocc 0).1
  have E2 := ae_all_iff.2 fun a : ℕ => (hocc a).2
  have E3 := ae_ae_psiN_le (Q := Q) hD hW hξ hm0 K
  have E4 := Field.ae_isLength_fieldX hD hW
  have E5 := Cube.ae_tendsto_average hd hξ hD hW hp hm hOcc hToll hρ (L := 1) one_pos le_rfl 0 one_pos le_rfl
  have E6 := ae_all_iff.2 fun a : ℕ => Chaos.ae_integral_chaosMeasure_eq (P := stdP) hW hp
    (a := (a : ℝ) + 1) (by positivity) hKc (Cube.continuous_wlim 1 0 1) hcc htsK
  have E7 : ∀ᵐ ω ∂stdP, ω ∈ ⋃ a : ℕ, Chaos.barrier stdP (stdWN d) Q a (cube 0 (1 + 1)) :=
    Chaos.measure_compl_iUnion_barrier hW hp hKc
  -- a sample with `M_X(w) > 0`
  set S : Set (ℕ → ℝ) := {ω | 0 < ∫⁻ x, ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) ∂(Chaos.chaosMeasure stdP (stdWN d) γ ω)}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hwm)).comp (Chaos.measurable_chaosMeasure γ))
  have hSpos : 0 < stdP S := Chaos.measure_lintegral_chaosMeasure_pos hW hp (ENNReal.measurable_ofReal.comp hwm)
    (Cube.lintegral_wlim_volume_pos 1 one_pos 0 one_pos)
  have : (ae (Measure.restrict stdP S)).NeBot := ae_neBot.2 (by rw [Ne, Measure.restrict_eq_zero]; exact hSpos.ne')
  obtain ⟨ω, hωS, h1, h2, h3, h4, h5, h6, h7⟩ := ((ae_restrict_mem hSm).and (ae_restrict_of_ae
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and E7)))))))).exists
  obtain ⟨a, ha⟩ := mem_iUnion.1 h7
  set A : ℝ := (a : ℝ) + 1
  have ha' : ω ∈ Chaos.barrier stdP (stdWN d) Q A (cube 0 (1 + 1)) := Chaos.barrier_mono (by simp [A]) subset_rfl ha
  have hlim := h2 a ha'
  simp only [Cube.height_sub_eq] at hlim h1
  -- the ψ₀ sums as `[0, ∞]` sums
  set Φ : ℕ → ℕ → Rd d → ℝ := fun n j x => psiN stdP (stdWN d) D ξ Q m K n j x ω with hΦdef
  have hΦ0 : ∀ n j x, 0 ≤ Φ n j x := fun n j x => psi0_nonneg _ _ _ _ _
  have hΦm : ∀ n j, Measurable (Φ n j) := fun n j =>
    (measurable_psiN_uncurry (P := stdP) (W := stdWN d) hD hW hm0 K n j).comp
      (f := fun x : Rd d => (ω, x)) (measurable_const.prodMk measurable_id)
  set a_ : ℕ → ℕ → ℝ≥0∞ := fun j n => ∫⁻ x, ENNReal.ofReal (Real.exp (d * (-Real.log 1 + n * Real.log m)) *
    wn m 1 0 1 n x * Φ n j x) with ha_def
  have hA : ∀ j, ∑' n, a_ j n < ⊤ := by
    intro j
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun n => lintegral_congr fun x => ?_)) (h1 j)
    rw [abs_of_nonneg (Cube.wn_nonneg m zero_le_one 0 1 n x), abs_of_nonneg (psi0_nonneg _ _ _ _ _)]
    rfl
  have hSA : ∀ j, ENNReal.ofReal (∑' n : ℕ, Real.exp (d * (-Real.log 1 + n * Real.log m)) *
      ∫ x, wn m 1 0 1 n x * Φ n j x) = ∑' n, a_ j n := by
    intro j
    have hfin : ∀ n, a_ j n ≠ ⊤ := fun n => ne_top_of_le_ne_top (hA j).ne (ENNReal.le_tsum n)
    have hterm : ∀ n : ℕ, Real.exp (d * (-Real.log 1 + n * Real.log m)) * ∫ x, wn m 1 0 1 n x * Φ n j x =
        (a_ j n).toReal := by
      intro n
      rw [← integral_const_mul]
      have hnn : 0 ≤ᵐ[volume] fun x => Real.exp (d * (-Real.log 1 + n * Real.log m)) * (wn m 1 0 1 n x * Φ n j x) :=
        Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Cube.wn_nonneg m zero_le_one 0 1 n x) (hΦ0 n j x))
      rw [integral_eq_lintegral_of_nonneg_ae hnn (((Cube.measurable_wn m 1 0 1 n).mul (hΦm n j)).const_mul
        _).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [mul_assoc]
    rw [tsum_congr hterm, ← ENNReal.tsum_toReal_eq hfin, ENNReal.ofReal_toReal (hA j).ne]
  -- the left limit
  have hlimE : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) * ∑' n, a_ j n) atTop
      (𝓝 (ENNReal.ofReal (cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLawF D ξ m) (psi0 m K) *
        Chaos.harmLim stdP (stdWN d) γ δ Q A (wlim 1 0 1) ω))) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hlim
    refine h.congr fun j => ?_
    show ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A))) * ∑' n : ℕ, Real.exp (d * (-Real.log 1 + n * Real.log m)) *
      ∫ x, wn m 1 0 1 n x * Φ n j x) = _
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hSA j]
  -- the right limit (MA-6's (13.5) along `ε_j = e^{−ξ√j}/v₊`)
  set ε : ℕ → ℝ := fun j => Real.exp (-(ξ * Real.sqrt j)) / vu with hεdef
  have hε : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => div_pos (Real.exp_pos _) hvu⟩
    have hs : Tendsto (fun j : ℕ => Real.sqrt j) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have he : Tendsto (fun j : ℕ => Real.exp (-(ξ * Real.sqrt j))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hs.const_mul_atTop hξ))
    simpa using he.div_const vu
  have hlimB := h5.comp hε
  set c' : ℝ := Real.exp (-(γ * A)) * vu ^ (γ / ξ)
  have hkey : ∀ j : ℕ, Real.exp (-(γ * (Real.sqrt j + A))) = c' * (ε j) ^ (γ / ξ) := by
    intro j
    simp only [c', hεdef]
    rw [Real.div_rpow (Real.exp_pos _).le hvu.le, ← Real.exp_mul]
    have hvu' : vu ^ (γ / ξ) ≠ 0 := (Real.rpow_pos_of_pos hvu _).ne'
    field_simp
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hlimB' : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) *
      ∫⁻ z in cube 0 1, Cube.scount ρ (D (fieldX stdP (stdWN d) ω)) (fun i => z i) 1 (ε j)) atTop
      (𝓝 (ENNReal.ofReal c' * (ENNReal.ofReal (Cube.cRho ξ γ δ D ρ m) *
        ∫⁻ z in cube 0 1, Chaos.chaosMeasure stdP (stdWN d) γ ω (cube (fun i => z i) 1)))) := by
    have h := ENNReal.Tendsto.const_mul hlimB (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c')
    refine h.congr fun j => ?_
    simp only [Function.comp]
    rw [hkey j]
    simp only [c']
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    ring
  have hle : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) * ∑' n, a_ j n ≤
      ENNReal.ofReal (Real.exp (-(γ * (Real.sqrt j + A)))) *
        ∫⁻ z in cube 0 1, Cube.scount ρ (D (fieldX stdP (stdWN d) ω)) (fun i => z i) 1 (ε j) := by
    intro j
    gcongr
    exact tsum_psiN_le hρ hm0 hξ.le K h4 h3 j
  have hfinal := le_of_tendsto_of_tendsto' hlimE hlimB' hle
  -- `M_X(w) = 2δ e^{γA} H^A_∞(w) > 0`
  have hMeq : ∫⁻ z in cube 0 1, Chaos.chaosMeasure stdP (stdWN d) γ ω (cube (fun i => z i) 1) =
      ENNReal.ofReal (∫ x, wlim 1 (0 : Fin d → ℝ) 1 x ∂(Chaos.chaosMeasure stdP (stdWN d) γ ω)) :=
    (Cube.ofReal_integral_wlim _ 1 0 le_rfl).symm
  have hIpos : 0 < ∫ x, wlim 1 (0 : Fin d → ℝ) 1 x ∂(Chaos.chaosMeasure stdP (stdWN d) γ ω) := by
    have h := hωS
    simp only [S, mem_ofPred_eq] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (Cube.integrable_wlim _ 1 0 le_rfl)
      (Eventually.of_forall fun x => Cube.wlim_nonneg 1 0 1 x)] at h
    exact ENNReal.ofReal_pos.1 h
  have hH : 0 < Chaos.harmLim stdP (stdWN d) γ δ Q A (wlim 1 0 1) ω := by
    have h := h6 a ha'
    rw [h] at hIpos
    have hc : 0 < 2 * δ * Real.exp (γ * A) := by positivity
    exact (mul_pos_iff_of_pos_left hc).1 hIpos
  have hLpos : 0 < ENNReal.ofReal (cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLawF D ξ m) (psi0 m K) *
      Chaos.harmLim stdP (stdWN d) γ δ Q A (wlim 1 0 1) ω) := ENNReal.ofReal_pos.2 (mul_pos hcpos hH)
  have hR := hLpos.trans_le hfinal
  have hc0 : ENNReal.ofReal (Cube.cRho ξ γ δ D ρ m) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hR
    exact lt_irrefl _ hR
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hc0)

end Final

end MinkowskiContent.Positivity
