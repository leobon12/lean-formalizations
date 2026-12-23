import NonposCharge.Proofs.S07Lip
import NonposCharge.Defs.S08

/-!
# Proposition 8.5 (`prop:conc`), part 3: finite catalogues

The fields are elements of `Fld d = ℕ → C(ℝ^d,ℝ)`. `sh u f` is `τ_u f`, `kf K v` the field `x ↦ ⟨v, k_{0,j,x}⟩`, `gk` the functional `g_κ` for the graphs `G 0, …, G k`.
Continuity, bounds, the Lipschitz property in the noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ}

/-- sequences of continuous fields -/
abbrev Fld (d : ℕ) := ℕ → C(Space d, ℝ)

/-- the sequence of functions -/
def co (f : Fld d) : ℕ → Space d → ℝ := fun j => f j

/-- `x ↦ x + u` -/
def trC (u : Space d) : C(Space d, Space d) := ⟨fun x => x + u, by fun_prop⟩

/-- `τ_u f` -/
def sh (u : Space d) (f : Fld d) : Fld d := fun j => (f j).comp (trC u)

theorem sh_apply (u : Space d) (f : Fld d) (j : ℕ) (x : Space d) : sh u f j x = f j (x + u) := rfl

theorem co_sh (u : Space d) (f : Fld d) : co (sh u f) = shiftLevels u (co f) := rfl

theorem continuous_trC : Continuous (trC : Space d → C(Space d, Space d)) := by
  have h : Continuous fun p : Space d × Space d => p.2 + p.1 := by fun_prop
  exact (ContinuousMap.curry ⟨_, h⟩).continuous

theorem continuous_sh : Continuous fun p : Space d × Fld d => sh p.1 p.2 :=
  continuous_pi fun j => ((continuous_apply j).comp continuous_snd).compCM (continuous_trC.comp continuous_fst)

theorem continuous_bandKer (K : NoiseKernel d) (s t : ℝ) : Continuous (bandKer K s t) := HigherDimLFPP.Upper.continuous_bandVec K.2 (scale_pos _) _

/-- the field of a shift of the noise -/
def kf (K : NoiseKernel d) (v : WhiteNoiseIndex d) : Fld d := fun j => ⟨fun x => ⟪v, bandKer K 0 (j : ℝ) x⟫, continuous_const.inner (continuous_bandKer K _ _)⟩

theorem kf_apply (K : NoiseKernel d) (v : WhiteNoiseIndex d) (j : ℕ) (x : Space d) : kf K v j x = ⟪v, bandKer K 0 (j : ℝ) x⟫ := rfl

theorem continuous_kf (K : NoiseKernel d) : Continuous (kf K) := by
  refine continuous_pi fun j => ?_
  have h : Continuous fun p : WhiteNoiseIndex d × Space d => ⟪p.1, bandKer K 0 (j : ℝ) p.2⟫ := continuous_fst.inner ((continuous_bandKer K _ _).comp continuous_snd)
  exact (ContinuousMap.curry ⟨_, h⟩).continuous

theorem kf_add (K : NoiseKernel d) (v w : WhiteNoiseIndex d) : kf K (v + w) = kf K v + kf K w := by
  funext j; ext x; simp only [Pi.add_apply, ContinuousMap.add_apply, kf_apply, inner_add_left]

/-- the translation of the noise -/
def tr (u : Space d) : WhiteNoiseIndex d ≃ₗᵢ[ℝ] WhiteNoiseIndex d := (HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Space d)) u one_pos).symm

theorem inner_tr (K : NoiseKernel d) (u : Space d) (v : WhiteNoiseIndex d) (s t : ℝ) (x : Space d) :
    ⟪tr u v, bandKer K s t x⟫ = ⟪v, bandKer K s t (x + u)⟫ := by
  have h := HigherDimLFPP.bandVec_sim K.2 (LinearIsometryEquiv.refl ℝ (Space d)) u one_pos (scale_pos (-t)) ((2 : ℝ) ^ (-s)) x
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, div_one] at h
  rw [add_comm x u, bandKer, bandKer, h, ← LinearIsometryEquiv.inner_map_map (tr u) v, tr, LinearIsometryEquiv.symm_apply_apply]

theorem sh_add_kf (K : NoiseKernel d) (u : Space d) (h : Fld d) (v : WhiteNoiseIndex d) : sh u (h + kf K v) = sh u h + kf K (tr u v) := by
  funext j; ext x
  change h j (x + u) + ⟪v, bandKer K 0 (j : ℝ) (x + u)⟫ = h j (x + u) + ⟪tr u v, bandKer K 0 (j : ℝ) x⟫
  rw [inner_tr]

theorem measurableSet_graph {A : Set (Space d)} (hA : A ∈ segGraphs d) : IsCompact A := by
  obtain ⟨-, -, F, rfl⟩ := hA
  exact F.isCompact_biUnion fun _ _ => isCompact_segment' _ _

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (G : ℕ → Set (Space d)) (k : ℕ)

/-- the fields of a setup as a random element of `Fld d` -/
def lev (ω : Ω) : Fld d := fun j => S.bandC 0 j ω

theorem co_lev (ω : Ω) : co (lev S ω) = S.levels ω := by
  funext j x; exact S.bandC_apply (Nat.cast_nonneg j) ω x

theorem measurable_lev : Measurable (lev S) := measurable_pi_iff.2 fun j => S.measurable_bandC 0 j

/-- `𝒥(A)` as a real number -/
def Jr (f : Fld d) (A : Set (Space d)) : ℝ := (S.markJ ξ η a M (co f) A).toReal

/-- `len(A)` as a real number -/
def lr (n : ℕ) (f : Fld d) (A : Set (Space d)) : ℝ := (graphLen ξ a (f n) A).toReal

/-- the part of `𝒥(A)` with the marks -/
def mk (f : Fld d) (A : Set (Space d)) : ℝ :=
  S.envC ξ η M.n * Real.exp (M.lam * M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) (co f) M.n A) +
    S.envC ξ η M.n * Real.exp (M.lam * M.w₁.mark (alphaPar K ξ) (S.kHat ξ η M) (co f) M.n A)

/-- `F_κ` -/
def Fr (f : Fld d) : ℝ := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one fun l => Jr S ξ η a M f (G l)

/-- the cap `log 2 + s/2` -/
def cap : ℝ := Real.log 2 + S.sN ξ η M.n / 2

/-- `g_κ` -/
def gk (f : Fld d) : ℝ := min (Real.log (Fr S ξ η a M G k f / S.envC ξ η M.n)) (cap S ξ η M)

variable {S ξ η a M G k}

theorem Jr_ne_top (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) : S.markJ ξ η a M (co f) A ≠ ∞ :=
  (markJ_lt_top S ξ η a M (graphLen_lt_top ξ a (f M.n).continuous hA)).ne

theorem Jr_eq (hξ : 0 < ξ) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) : Jr S ξ η a M f A = lr ξ a M.n f A + mk S ξ η M f A := by
  have hC := (S.envC_pos hξ η M.n).le
  have h1 : graphLen ξ a (co f M.n) A ≠ ∞ := (graphLen_lt_top ξ a (f M.n).continuous hA).ne
  rw [Jr, Setup.markJ, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), add_assoc]
  rfl

theorem two_envC_le (hξ : 0 < ξ) (hM : M.Valid) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) : 2 * S.envC ξ η M.n ≤ Jr S ξ η a M f A :=
  (ENNReal.ofReal_le_iff_le_toReal (Jr_ne_top f hA)).1 (le_markJ S hξ η a M (zero_le_one.trans hM.one_le) _ A)

theorem Jr_pos (hξ : 0 < ξ) (hM : M.Valid) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) : 0 < Jr S ξ η a M f A :=
  (mul_pos two_pos (S.envC_pos hξ η M.n)).trans_le (two_envC_le hξ hM f hA)

theorem continuous_Jr (hξ : 0 < ξ) (hM : M.Valid) {A : Set (Space d)} (hA : A ∈ segGraphs d) : Continuous fun f => Jr S ξ η a M f A :=
  continuous_iff_continuousAt.2 fun f => (ENNReal.tendsto_toReal (Jr_ne_top f hA)).comp
    ((continuous_markJ S hξ η a M (zero_le_one.trans hM.one_le) hM.le hA).tendsto f)

theorem two_envC_le_Fr (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : 2 * S.envC ξ η M.n ≤ Fr S ξ η a M G k f :=
  Finset.le_inf' _ _ fun l _ => two_envC_le hξ hM f (hG l)

theorem Fr_pos (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : 0 < Fr S ξ η a M G k f :=
  (mul_pos two_pos (S.envC_pos hξ η M.n)).trans_le (two_envC_le_Fr hξ hM hG f)

theorem Fr_le (f : Fld d) {l : ℕ} (hl : l ≤ k) : Fr S ξ η a M G k f ≤ Jr S ξ η a M f (G l) :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

theorem exists_Fr_eq (f : Fld d) : ∃ l ≤ k, Fr S ξ η a M G k f = Jr S ξ η a M f (G l) := by
  obtain ⟨l, hl, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (k + 1)) Finset.nonempty_range_add_one fun l => Jr S ξ η a M f (G l)
  exact ⟨l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), h⟩

theorem continuous_Fr (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Continuous (Fr S ξ η a M G k) :=
  Continuous.finset_inf'_apply _ fun l _ => continuous_Jr hξ hM (hG l)

theorem continuous_gk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Continuous (gk S ξ η a M G k) :=
  (((continuous_Fr hξ hM hG).div_const _).log fun f => (div_pos (Fr_pos hξ hM hG f) (S.envC_pos hξ η M.n)).ne').min continuous_const

theorem gk_le_cap (f : Fld d) : gk S ξ η a M G k f ≤ cap S ξ η M := min_le_right _ _

theorem cap_pos : 0 < cap S ξ η M := by
  have := S.one_le_sN ξ η M.n
  have := Real.log_pos one_lt_two
  unfold cap; linarith

theorem gk_nonneg (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : 0 ≤ gk S ξ η a M G k f := by
  refine le_min (Real.log_nonneg ?_) cap_pos.le
  rw [one_le_div (S.envC_pos hξ η M.n)]
  linarith [two_envC_le_Fr (S := S) (η := η) (a := a) (k := k) hξ hM hG f, S.envC_pos hξ η M.n]

theorem gk_le_log (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) {l : ℕ} (hl : l ≤ k) :
    gk S ξ η a M G k f ≤ Real.log (Jr S ξ η a M f (G l) / S.envC ξ η M.n) :=
  (min_le_left _ _).trans (Real.log_le_log (div_pos (Fr_pos hξ hM hG f) (S.envC_pos hξ η M.n)) (div_le_div_of_nonneg_right (Fr_le f hl) (S.envC_pos hξ η M.n).le))

variable (K) in
/-- The Lipschitz property of the mark part, with a constant which depends on `K` only. -/
theorem exists_mk_lip : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ η : ℝ} {M : MarkData d}, 0 < ξ → M.Valid →
    ∀ (h : Fld d) (v v' : WhiteNoiseIndex d) (A : Set (Space d)), mk S ξ η M (h + kf K v) A ≤ Real.exp (C * M.lam * ‖v - v'‖) * mk S ξ η M (h + kf K v') A := by
  obtain ⟨C, hC, hb⟩ := exists_sliceBound K
  refine ⟨C, hC, fun {Ω _ P} S {ξ η M} hξ hM h v v' A => ?_⟩
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have key : ∀ w : Target d M.m, S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (co (h + kf K v)) M.n A) ≤
      Real.exp (C * M.lam * ‖v - v'‖) * (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (co (h + kf K v')) M.n A)) := by
    intro w
    have h0 : w.mark (alphaPar K ξ) (S.kHat ξ η M) (co (h + kf K v)) M.n A ≤ w.mark (alphaPar K ξ) (S.kHat ξ η M) (co (h + kf K v')) M.n A + C * ‖v - v'‖ := by
      obtain ⟨B, hB, h1, h2⟩ := hb w (M.n - M.m) (v - v')
      refine Target.mark_le_add w (kHat_nonneg S ξ η M) (by positivity) hB (fun τ x hx hxτ l hl => ?_) h2
      convert h1 τ x hx.2 hxτ l hl using 3
      simp only [co, Pi.add_apply, ContinuousMap.add_apply, kf_apply, windowKer, inner_sub_left, inner_sub_right]
      ring
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h0 hl])) (S.envC_pos hξ η M.n).le
  rw [mk, mk, mul_add]
  exact add_le_add (key _) (key _)

theorem mk_nonneg (hξ : 0 < ξ) (f : Fld d) (A : Set (Space d)) : 0 ≤ mk S ξ η M f A := by
  have := S.envC_pos hξ η M.n
  unfold mk; positivity

omit [NeZero d] in
theorem abs_inner_bandKer_le (n : ℕ) (v : WhiteNoiseIndex d) (x : Space d) : |⟪v, bandKer K 0 (n : ℝ) x⟫| ≤ √n * ‖v‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm, norm_bandKer K (Nat.cast_nonneg n)]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  rw [sub_zero]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.log_two_lt_d9.le.trans (by norm_num))

/-- `g_κ` is Lipschitz in the noise. -/
theorem exists_gk_lip (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) :
    ∃ L : ℝ≥0, ∀ (h : Fld d) (v v' : WhiteNoiseIndex d), |gk S ξ η a M G k (h + kf K v) - gk S ξ η a M G k (h + kf K v')| ≤ L * ‖v - v'‖ := by
  obtain ⟨C, hC, hmk⟩ := exists_mk_lip K
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hs := Real.sqrt_nonneg (M.n : ℝ)
  refine ⟨⟨ξ * √M.n + C * M.lam, by positivity⟩, ?_⟩
  have key : ∀ (h : Fld d) (v v' : WhiteNoiseIndex d), gk S ξ η a M G k (h + kf K v) ≤ gk S ξ η a M G k (h + kf K v') + (ξ * √M.n + C * M.lam) * ‖v - v'‖ := by
    intro h v v'
    have hn := norm_nonneg (v - v')
    set δ := (ξ * √M.n + C * M.lam) * ‖v - v'‖ with hδ
    have hδ0 : 0 ≤ δ := by positivity
    obtain ⟨l, hl', hFl⟩ := exists_Fr_eq (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) (h + kf K v')
    have hJ : Jr S ξ η a M (h + kf K v) (G l) ≤ Real.exp δ * Jr S ξ η a M (h + kf K v') (G l) := by
      rw [Jr_eq hξ _ (hG l), Jr_eq hξ _ (hG l), mul_add]
      refine add_le_add ?_ ((hmk S hξ hM h v v' (G l)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mk_nonneg hξ _ _)))
      · have h1 := graphLen_le_of_abs_le hξ.le a (measurableSet_graph (hG l)).measurableSet (f := (h + kf K v) M.n) (f' := (h + kf K v') M.n)
          (M := √M.n * ‖v - v'‖) fun x _ => by
            have := abs_inner_bandKer_le (K := K) M.n (v - v') x
            rwa [inner_sub_left, ← kf_apply, ← kf_apply, ← add_sub_add_left_eq_sub _ _ (h M.n x)] at this
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (graphLen_lt_top ξ a ((h + kf K v') M.n).continuous (hG l)).ne) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
        refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg)
        have : 0 ≤ C * M.lam * ‖v - v'‖ := by positivity
        rw [hδ]; linarith
      · have : 0 ≤ ξ * √M.n * ‖v - v'‖ := by positivity
        rw [hδ]; linarith
    have hE := S.envC_pos hξ η M.n
    refine le_trans (min_le_min ?_ le_rfl) (le_trans (min_le_min_left _ (le_add_of_nonneg_right hδ0)) (min_add_add_right _ _ δ).le)
    have h3 := Fr_pos (a := a) (k := k) hξ hM hG (h + kf K v') (S := S) (η := η)
    rw [← Real.log_exp δ, ← Real.log_mul (div_pos h3 hE).ne' (Real.exp_pos _).ne']
    refine Real.log_le_log (div_pos (Fr_pos hξ hM hG _) hE) ?_
    rw [div_mul_eq_mul_div, mul_comm (Fr _ _ _ _ _ _ _ _), hFl]
    exact div_le_div_of_nonneg_right ((Fr_le _ hl').trans hJ) hE.le
  intro h v v'
  have h1 := key h v v'
  have h2 := key h v' v
  rw [norm_sub_rev] at h2
  change _ ≤ (ξ * √M.n + C * M.lam) * ‖v - v'‖
  rw [abs_le]; constructor <;> linarith

end NonposCharge.Proofs.Mean
