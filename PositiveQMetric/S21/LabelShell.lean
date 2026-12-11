import PositiveQMetric.S21.LabelChrono
import PositiveQMetric.S19.ShellMeshB2

/-!
# T4-ShellProb: the label certificate's thin-shell clause holds with high probability

Task T4-ShellProb (QAUDIT-9 §F2, §G2.3; clause (b) of `T21R5LabelCert`, `S21/T21R5R4.lean`): Lemma 13.36
at a label. Target: `T21R5LabelShellProb p Ecan Dcomp C r₀` (`S21/LabelChrono.lean:55`).

**Result.** `t21r5_labelShellProb_holds`: for strong `Ecan`, `Dcomp` with almost surely `Ecan ≤ C·Dcomp`
and every `r₀`, from ONE named hypothesis `T4ShellLemma1336Inputs p Ecan r₀`: Lemma 13.36's open inputs
(U3 `S19.U3LocalReconstructionInput`, (13.1) on the patch templates `S19.SV13_2CoreConnectionInput`,
the deterministic-point moment `S19.SV13_3PointMomentInput`; the hypotheses of
`s19_lemma13_37_of_shellMesh` other than U8) for some admissible shell family inside `(r₀, 15/4)`, at
the SINGLE configuration centre `0`, scale `1` (`T4ShellInputsAt … 0 one_pos`). U8 is the hypothesis
`hEC` (with `C > 0` derived, `t4sp_C_pos`). The geometric side of the hypothesis is inhabited for every
`0 ≤ r₀ < 15/4` by the explicit family `t4spR r₀` (`t4sp_lemma1336Inputs_of_explicit`); the design
instance `r₀ = 3` is `t21r5_labelShellProb_design`. The uniform form `t21r5_labelShellProb_uniform`
fixes `εA` and `Rsh` for any prescribed ratio `cR > 0` before the failure probability (only `Hr` depends
on it). Consumer: `t21r5_labelChrono_prob_of_inputs` (T4-Chrono's clause (c) without its named
hypothesis).

**Coverage of `r₀`.** Every real `r₀` for which the named hypothesis holds; its geometric side is
inhabited exactly for `0 ≤ r₀ < 15/4` by the explicit family, in particular the briefed range `(3, 15/4)`
and the design value `r₀ = 3`.

**Route.**
1. *Base configuration* (`t4sp_base_bound`): `s19_lemma13_37_of_shellMesh` at `z = 0`, `ρ = 1`,
   `c = cR = C/2` gives the arm charge `ε` and, almost surely, Lemma 13.36's connectors (13.33) with the
   shell costs `H_k` in the unit `fieldUnit ξ Q g 1 0 = 1` (the field is normalized) and a finite
   discounted series `Σ q^k H_k`, `q = ε/(cR+ε)`. Deterministically the least all-arm excess of the `k`-th
   shell is at most `H_k` (`t4sp_shellExcess_le_of_connectors`), so the contract's series is at most
   `Σ q^k H_k + Σ q^k`, an almost surely finite a.e.-measurable variable; its tail gives `Hr`
   (`t4sp_exists_tail_small`, `t4sp_base_of_connectors`). No Markov bound and no moment order is needed
   at this step.
2. *Every site and level* (`t4sp_shellFail_le_base`): the field `g' = g(z + 64^j ·) − g_{64^j}(z)` has
   the law of `g`, and both strong metrics satisfy `M_g(z + 64^j x, z + 64^j y) = s_{64^j}(z) · M_{g'}(x, y)`
   almost surely (`S13.ae_strong_similarity`). Deterministically the excess of the dilated shells in the
   unit `σ s` is at most the base excess in the unit `s` (`t4sp_shellExcess_le_of_similarity`: arms pull
   back to arms, `D`-lengths scale by `σ`, the constrained set distance by at most `σ`), so the failure
   event at `(z, j)` lies, up to a null set, in the preimage of the base failure event under the
   law-preserving map (`s21_measure_le_of_preimage`). One configuration therefore suffices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-! ### Deterministic: the shell excess is bounded by Lemma 13.36's connector costs -/

section Det

variable {d : ℕ}

/-- **The least all-arm excess is at most the connector cost** (one outcome). If every two finite
`D`-arms crossing the `k`-th closed shell have an `E`-connector inside the open shell of cost
`≤ ε (len_D A⁻ + len_D A⁺) + s H_k` (Lemma 13.36's (13.33), `S19.B2ShellConnectors`), then the
excess `s21BShellExcess` of the `k`-th shell is at most `H_k`. -/
theorem t4sp_shellExcess_le_of_connectors {D E : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ}
    {ε s : ℝ} (hs : 0 < s) {H : ℕ → ℝ≥0∞}
    (hconn : S19.B2ShellConnectors D E z R ε (ENNReal.ofReal s) H) (k : ℕ) :
    s21BShellExcess D E z R ε s k ≤ H k := by
  unfold s21BShellExcess
  refine iSup_le fun Am => iSup_le fun am => iSup_le fun bm => iSup_le fun hAm =>
    iSup_le fun hDm => iSup_le fun hlm => iSup_le fun Ap => iSup_le fun ap => iSup_le fun bp =>
    iSup_le fun hAp => iSup_le fun hDp => iSup_le fun hlp => ?_
  obtain ⟨tm, htm, tp, htp, γ, c₀, c₁, hγ, h0, h1, hmaps, hlen⟩ :=
    hconn k Am Ap am bm ap bp hAm hAp hDm hDp hlm hlp
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hx : (⟨γ c₀, hmaps (left_mem_Icc.mpr hγ.1)⟩ : S19.b2Shell z R k) ∈
      Subtype.val ⁻¹' (Am '' Icc am bm) := ⟨tm, htm, h0.symm⟩
  have hy : (⟨γ c₁, hmaps (right_mem_Icc.mpr hγ.1)⟩ : S19.b2Shell z R k) ∈
      Subtype.val ⁻¹' (Ap '' Icc ap bp) := ⟨tp, htp, h1.symm⟩
  have hI : E.internalSetDist (S19.b2Shell z R k) (Subtype.val ⁻¹' (Am '' Icc am bm))
      (Subtype.val ⁻¹' (Ap '' Icc ap bp)) ≤ E.len γ c₀ c₁ :=
    (E.internalSetDist_le _ hx hy).trans (E.internal_le_len _ hγ hmaps)
  rw [ENNReal.div_le_iff hs0 ENNReal.ofReal_ne_top, tsub_le_iff_right]
  calc _ ≤ E.len γ c₀ c₁ := hI
    _ ≤ _ := hlen
    _ = _ := by ring

/-- **The shell contract from the connectors** (one outcome): if the discounted series of the
connector costs plus the unit slack is at most `Hr`, the shell contract holds. -/
theorem t4sp_shellContract_of_connectors {D E : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ}
    {ε s q Hr : ℝ} (hs : 0 < s) {H : ℕ → ℝ≥0∞}
    (hconn : S19.B2ShellConnectors D E z R ε (ENNReal.ofReal s) H)
    (hHr : ∑' k, ENNReal.ofReal (q ^ k) * (H k + 1) ≤ ENNReal.ofReal Hr) :
    S21BShellContract D E z R ε s q Hr :=
  (ENNReal.tsum_le_tsum fun k => by
    gcongr
    exact t4sp_shellExcess_le_of_connectors hs hconn k).trans hHr

/-! ### Deterministic: the shell excess under a similarity -/

/-- The cubical distance from the centre of a dilation. -/
theorem t4sp_linfDist_dilation (r : Scale) (z y : Space d) :
    linfDist z (s21Dilation r z y) = r.1 * linfDist 0 y := by
  rw [t21lc_linfDist_eq, t21lc_linfDist_eq]
  show cubicalRadius (z + r.1 • y - z) = r.1 * cubicalRadius (y - 0)
  rw [add_sub_cancel_left, sub_zero, s21_cubicalRadius_smul r.2]

theorem t4sp_linfDist_dilation_symm (r : Scale) (z x : Space d) :
    linfDist z x = r.1 * linfDist 0 ((s21Dilation r z).symm x) := by
  conv_lhs => rw [← (s21Dilation r z).apply_symm_apply x]
  exact t4sp_linfDist_dilation r z _

theorem t4sp_continuous_dilation_symm (r : Scale) (z : Space d) :
    Continuous (s21Dilation r z).symm := by
  change Continuous fun y : Space d => r.1⁻¹ • (y - z)
  fun_prop

/-- Crossing arms of the dilated shells pull back to crossing arms of the base shells. -/
theorem t4sp_shellArm_dilation (r : Scale) (z : Space d) (R : ℕ → ℝ) (k : ℕ) {A : ℝ → Space d}
    {a b : ℝ} (h : S19.b2ShellArm z (fun k => r.1 * R k) k A a b) :
    S19.b2ShellArm 0 R k (fun t => (s21Dilation r z).symm (A t)) a b := by
  have hl : ∀ t, linfDist z (A t) = r.1 * linfDist 0 ((s21Dilation r z).symm (A t)) :=
    fun t => t4sp_linfDist_dilation_symm r z (A t)
  obtain ⟨hab, hc, hmem, hend⟩ := h
  refine ⟨hab, (t4sp_continuous_dilation_symm r z).comp_continuousOn hc, fun t ht => ?_, ?_⟩
  · have h1 := hmem t ht
    rw [hl t] at h1
    exact ⟨le_of_mul_le_mul_left h1.1 r.2, le_of_mul_le_mul_left h1.2 r.2⟩
  · rw [hl a, hl b] at hend
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mul_left_cancel₀ r.2.ne' h1, mul_left_cancel₀ r.2.ne' h2⟩
    · exact Or.inr ⟨mul_left_cancel₀ r.2.ne' h1, mul_left_cancel₀ r.2.ne' h2⟩

/-- The dilated shell is the image of the base shell. -/
theorem t4sp_shell_dilation (r : Scale) (z : Space d) (R : ℕ → ℝ) (k : ℕ) :
    S19.b2Shell z (fun k => r.1 * R k) k = s21Dilation r z '' S19.b2Shell 0 R k := by
  ext x
  constructor
  · intro hx
    refine ⟨(s21Dilation r z).symm x, ?_, (s21Dilation r z).apply_symm_apply x⟩
    have h1 : r.1 * R k < linfDist z x ∧ linfDist z x < r.1 * R (k + 1) := hx
    rw [t4sp_linfDist_dilation_symm r z x] at h1
    exact ⟨lt_of_mul_lt_mul_left h1.1 r.2.le, lt_of_mul_lt_mul_left h1.2 r.2.le⟩
  · rintro ⟨y, hy, rfl⟩
    have h1 : R k < linfDist 0 y ∧ linfDist 0 y < R (k + 1) := hy
    show r.1 * R k < linfDist z (s21Dilation r z y) ∧ linfDist z (s21Dilation r z y) < r.1 * R (k + 1)
    rw [t4sp_linfDist_dilation r z y]
    exact ⟨mul_lt_mul_of_pos_left h1.1 r.2, mul_lt_mul_of_pos_left h1.2 r.2⟩

section Sim

variable {D₁ D₂ : ExtMetric (Space d)} (e : Space d ≃ Space d) {σ : ℝ} (hσ : 0 < σ)
  (hD : ∀ x y, D₁ (e x, e y) = ENNReal.ofReal σ * D₂ (x, y))
include hD

/-- Lengths scale by the factor. -/
theorem t4sp_len_of_similarity (A : ℝ → Space d) (a b : ℝ) :
    D₁.len A a b = ENNReal.ofReal σ * D₂.len (fun t => e.symm (A t)) a b := by
  let g : D₂.Space → D₁.Space := fun x => D₁.pt (e (D₂.val x))
  have hg : ∀ x y, edist (g x) (g y) = ENNReal.ofReal σ * edist x y := fun x y => hD _ _
  have hcomp : D₁.pt ∘ A = g ∘ (D₂.pt ∘ fun t => e.symm (A t)) := by
    funext t
    change D₁.pt (A t) = D₁.pt (e (e.symm (A t)))
    rw [e.apply_symm_apply]
  unfold ExtMetric.len
  rw [hcomp, curveLength_comp_of_edist_eq hg]

include hσ in
/-- Curves pull back to curves. -/
theorem t4sp_isCurve_of_similarity {A : ℝ → Space d} {a b : ℝ} (h : D₁.IsCurve A a b) :
    D₂.IsCurve (fun t => e.symm (A t)) a b := by
  refine ⟨h.1, ?_⟩
  let f : D₁.Space → D₂.Space := fun x => D₂.pt (e.symm (D₁.val x))
  have hf : ∀ x y, edist (f x) (f y) = ENNReal.ofReal σ⁻¹ * edist x y := by
    intro x y
    have h' := hD (e.symm (D₁.val x)) (e.symm (D₁.val y))
    simp only [Equiv.apply_symm_apply] at h'
    change D₂ (e.symm (D₁.val x), e.symm (D₁.val y)) =
      ENNReal.ofReal σ⁻¹ * D₁ (D₁.val x, D₁.val y)
    rw [h', ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), inv_mul_cancel₀ hσ.ne',
      ENNReal.ofReal_one, one_mul]
  have hfL : LipschitzWith (Real.toNNReal σ⁻¹) f := fun x y => by
    rw [hf, ENNReal.ofReal]
  have hcomp : D₂.pt ∘ (fun t => e.symm (A t)) = f ∘ (D₁.pt ∘ A) := rfl
  rw [hcomp]
  exact hfL.continuous.comp_continuousOn h.2

include hσ in
/-- Constrained set distances: the image configuration costs at most the factor times the base one. -/
theorem t4sp_internalSetDist_le_of_similarity (U₂ K₁ K₂ : Set (Space d)) :
    D₁.internalSetDist (e '' U₂) (Subtype.val ⁻¹' (e '' K₁)) (Subtype.val ⁻¹' (e '' K₂)) ≤
      ENNReal.ofReal σ * D₂.internalSetDist U₂ (Subtype.val ⁻¹' K₁) (Subtype.val ⁻¹' K₂) := by
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  let f : D₂.Space ≃ D₁.Space :=
    { toFun := fun a => D₁.pt (e (D₂.val a))
      invFun := fun b => D₂.pt (e.symm (D₁.val b))
      left_inv := fun a => e.symm_apply_apply a
      right_inv := fun b => e.apply_symm_apply b }
  have hf : ∀ a b, edist (f a) (f b) = ENNReal.ofReal σ * edist a b := fun a b => hD _ _
  have hU : f '' (D₂.pt '' U₂) = D₁.pt '' (e '' U₂) := by
    rw [image_image, image_image]
    rfl
  unfold ExtMetric.internalSetDist
  simp only [ENNReal.mul_iInf_of_ne hσ0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  have hx' : (⟨e x.1, mem_image_of_mem e x.2⟩ : e '' U₂) ∈ Subtype.val ⁻¹' (e '' K₁) :=
    mem_image_of_mem e hx
  have hy' : (⟨e y.1, mem_image_of_mem e y.2⟩ : e '' U₂) ∈ Subtype.val ⁻¹' (e '' K₂) :=
    mem_image_of_mem e hy
  refine (iInf₂_le _ hx').trans ((iInf₂_le _ hy').trans (le_of_eq ?_))
  have ht := internalEDist_image_of_edist_eq f hσ0 ENNReal.ofReal_ne_top hf (D₂.pt '' U₂)
    (D₂.pt x.1) (D₂.pt y.1)
  rw [hU] at ht
  exact ht

end Sim

/-- **The shell excess under a similarity** (one outcome). If `D₁, E₁` are the pull-forwards of
`D₂, E₂` by the dilation `x ↦ z + r x` with the factor `σ > 0` (`D₁(z + r x, z + r y) = σ D₂(x, y)`,
same for `E`), then the excess of the dilated shells `r R_k` about `z` in the unit `σ s` is at most
the excess of the base shells `R_k` about `0` in the unit `s`: every pair of crossing arms pulls
back to a pair of crossing arms, the lengths scale by `σ` and the constrained set distance by at
most `σ`. -/
theorem t4sp_shellExcess_le_of_similarity {D₁ E₁ D₂ E₂ : ExtMetric (Space d)} (r : Scale)
    (z : Space d) {σ : ℝ} (hσ : 0 < σ)
    (hD : ∀ x y, D₁ (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal σ * D₂ (x, y))
    (hE : ∀ x y, E₁ (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal σ * E₂ (x, y))
    (R : ℕ → ℝ) (ε : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    s21BShellExcess D₁ E₁ z (fun k => r.1 * R k) ε (σ * s) k ≤
      s21BShellExcess D₂ E₂ 0 R ε s k := by
  set e := s21Dilation r z with he
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hσt : ENNReal.ofReal σ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  conv_lhs => unfold s21BShellExcess
  refine iSup_le fun Am => iSup_le fun am => iSup_le fun bm => iSup_le fun hAm =>
    iSup_le fun hDm => iSup_le fun hlm => iSup_le fun Ap => iSup_le fun ap => iSup_le fun bp =>
    iSup_le fun hAp => iSup_le fun hDp => iSup_le fun hlp => ?_
  set Am' : ℝ → Space d := fun t => e.symm (Am t) with hAm'def
  set Ap' : ℝ → Space d := fun t => e.symm (Ap t) with hAp'def
  have hlenm := t4sp_len_of_similarity e hD Am am bm
  have hlenp := t4sp_len_of_similarity e hD Ap ap bp
  have hlm' : D₂.len Am' am bm < ⊤ := by
    rw [hlenm] at hlm
    exact ENNReal.lt_top_of_mul_ne_top_right hlm.ne hσ0
  have hlp' : D₂.len Ap' ap bp < ⊤ := by
    rw [hlenp] at hlp
    exact ENNReal.lt_top_of_mul_ne_top_right hlp.ne hσ0
  have hAm' : S19.b2ShellArm 0 R k Am' am bm := t4sp_shellArm_dilation r z R k hAm
  have hAp' : S19.b2ShellArm 0 R k Ap' ap bp := t4sp_shellArm_dilation r z R k hAp
  have hDm' : D₂.IsCurve Am' am bm := t4sp_isCurve_of_similarity e hσ hD hDm
  have hDp' : D₂.IsCurve Ap' ap bp := t4sp_isCurve_of_similarity e hσ hD hDp
  -- the constrained set distance
  have himm : Am '' Icc am bm = e '' (Am' '' Icc am bm) := by
    rw [image_image]; simp only [hAm'def, Equiv.apply_symm_apply]
  have himp : Ap '' Icc ap bp = e '' (Ap' '' Icc ap bp) := by
    rw [image_image]; simp only [hAp'def, Equiv.apply_symm_apply]
  have hI : E₁.internalSetDist (S19.b2Shell z (fun k => r.1 * R k) k)
      (Subtype.val ⁻¹' (Am '' Icc am bm)) (Subtype.val ⁻¹' (Ap '' Icc ap bp)) ≤
      ENNReal.ofReal σ * E₂.internalSetDist (S19.b2Shell 0 R k)
        (Subtype.val ⁻¹' (Am' '' Icc am bm)) (Subtype.val ⁻¹' (Ap' '' Icc ap bp)) := by
    rw [himm, himp, t4sp_shell_dilation r z R k]
    exact t4sp_internalSetDist_le_of_similarity e hσ hE _ _ _
  set I₂ := E₂.internalSetDist (S19.b2Shell 0 R k)
    (Subtype.val ⁻¹' (Am' '' Icc am bm)) (Subtype.val ⁻¹' (Ap' '' Icc ap bp)) with hI₂
  set A₂ := ENNReal.ofReal ε * (D₂.len Am' am bm + D₂.len Ap' ap bp) with hA₂
  have hA₁ : ENNReal.ofReal ε * (D₁.len Am am bm + D₁.len Ap ap bp) = ENNReal.ofReal σ * A₂ := by
    rw [hlenm, hlenp, hA₂]; ring
  have hterm : (E₁.internalSetDist (S19.b2Shell z (fun k => r.1 * R k) k)
      (Subtype.val ⁻¹' (Am '' Icc am bm)) (Subtype.val ⁻¹' (Ap '' Icc ap bp)) -
        ENNReal.ofReal ε * (D₁.len Am am bm + D₁.len Ap ap bp)) / ENNReal.ofReal (σ * s) ≤
      (I₂ - A₂) / ENNReal.ofReal s := by
    rw [hA₁, ENNReal.ofReal_mul hσ.le]
    calc _ ≤ (ENNReal.ofReal σ * I₂ - ENNReal.ofReal σ * A₂) /
          (ENNReal.ofReal σ * ENNReal.ofReal s) := ENNReal.div_le_div_right (tsub_le_tsub_right hI _) _
      _ = ENNReal.ofReal σ * (I₂ - A₂) / (ENNReal.ofReal σ * ENNReal.ofReal s) := by
          rw [ENNReal.mul_sub (fun _ _ => hσt)]
      _ = (I₂ - A₂) / ENNReal.ofReal s := ENNReal.mul_div_mul_left _ _ hσ0 hσt
  refine hterm.trans ?_
  unfold s21BShellExcess
  exact le_iSup_of_le Am' <| le_iSup_of_le am <| le_iSup_of_le bm <| le_iSup_of_le hAm' <|
    le_iSup_of_le hDm' <| le_iSup_of_le hlm' <| le_iSup_of_le Ap' <| le_iSup_of_le ap <|
    le_iSup_of_le bp <| le_iSup_of_le hAp' <| le_iSup_of_le hDp' <| le_iSup_of_le hlp' le_rfl

/-- **The shell contract under a similarity** (one outcome): the base contract (shells `R_k` about
`0`, unit `s`) gives the contract of the dilated configuration (shells `r R_k` about `z`, unit `σ s`). -/
theorem t4sp_shellContract_of_similarity {D₁ E₁ D₂ E₂ : ExtMetric (Space d)} (r : Scale)
    (z : Space d) {σ : ℝ} (hσ : 0 < σ)
    (hD : ∀ x y, D₁ (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal σ * D₂ (x, y))
    (hE : ∀ x y, E₁ (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal σ * E₂ (x, y))
    (R : ℕ → ℝ) {ε s q Hr : ℝ} (hs : 0 < s) (h : S21BShellContract D₂ E₂ 0 R ε s q Hr) :
    S21BShellContract D₁ E₁ z (fun k => r.1 * R k) ε (σ * s) q Hr :=
  (ENNReal.tsum_le_tsum fun k => by
    gcongr
    exact t4sp_shellExcess_le_of_similarity r z hσ hD hE R ε hs k).trans h

end Det

/-! ### Invariance in law: every site and level reduces to the base configuration -/

/-- **Every label's shell-contract failure is at most the base failure** (translation and scaling
in law). For strong rules `D`, `E`, every site `z` and level `j`, the probability that the contract
of the shells `64^j R_k` about `z` in the label unit `s21Unit p (64^j) z` fails is at most the
probability that the contract of the shells `R_k` about `0` in the unit `1` fails. The field
`g' = g(z + 64^j ·) − g_{64^j}(z)` has the law of `g` (`map_affineComp_sub_sphereAvg`), and
both metrics satisfy `M_g(z + 64^j x, z + 64^j y) = s21Unit p (64^j) z g · M_{g'}(x, y)` almost surely
(`S13.ae_strong_similarity`); `t4sp_shellContract_of_similarity` transports the contract. No
measurability of the contract event is needed (`s21_measure_le_of_preimage`). -/
theorem t4sp_shellFail_le_base (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (R : ℕ → ℝ) (ε q Hr : ℝ) (z : Space p.d) (j : ℤ) :
    normLGFLaw p.d {g | ¬ S21BShellContract (D g).toExtMetric (E g).toExtMetric z
      (fun k => (64 : ℝ) ^ j * R k) ε (s21Unit p ((64 : ℝ) ^ j) z g) q Hr} ≤
    normLGFLaw p.d {g | ¬ S21BShellContract (D g).toExtMetric (E g).toExtMetric 0 R ε 1 q Hr} := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h64 : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  let lam : Scale := ⟨(64 : ℝ) ^ j, h64⟩
  set μ := normLGFLaw p.d
  set gm : Distribution p.d → Distribution p.d := fun h =>
    addConst (affineComp lam.1 z h) (-sphereAvg h lam.1 z) with hgmdef
  have hsimD := S13.ae_strong_similarity p D hD.2.1 (Q p) μ id hnorm lam z
    (hD.2.2 μ id hplus lam z)
  have hsimE := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm lam z
    (hE.2.2 μ id hplus lam z)
  have hg : Measurable gm := (hnorm.1.measurable.affineComp lam.1 z).addConst
    ((measurable_sphereAvg_left lam.1 z).comp hnorm.1.measurable).neg
  have hmap : μ.map gm = μ := by
    have := hnorm.map_affineComp_sub_sphereAvg hd2 lam.2 z
    simpa [Measure.map_id] using this
  set W₀ := {g | ¬ S21BShellContract (D g).toExtMetric (E g).toExtMetric z
      (fun k => (64 : ℝ) ^ j * R k) ε (s21Unit p ((64 : ℝ) ^ j) z g) q Hr} with hW₀
  set W₁ := {g | ¬ S21BShellContract (D g).toExtMetric (E g).toExtMetric 0 R ε 1 q Hr} with hW₁
  have hsub : ∀ᵐ h ∂μ, h ∈ W₀ → gm h ∈ W₁ := by
    filter_upwards [hsimD, hsimE] with h hDh hEh hW hc
    apply hW
    set σ := lam.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h lam.1 z) with hσdef
    have hσ : 0 < σ := mul_pos (Real.rpow_pos_of_pos lam.2 _) (Real.exp_pos _)
    have hunit : s21Unit p ((64 : ℝ) ^ j) z h = σ * 1 := by
      rw [mul_one, s21Unit, abs_of_pos h64]
    rw [hunit]
    exact t4sp_shellContract_of_similarity lam z hσ (fun x y => hDh x y) (fun x y => hEh x y) R
      one_pos hc
  have hle : μ W₀ ≤ μ (gm ⁻¹' W₁) := by
    apply measure_mono_ae
    filter_upwards [hsub] with h hh hW
    exact hh hW
  exact hle.trans (s21_measure_le_of_preimage μ hg hmap W₁)

/-! ### The base configuration: an almost surely finite dominating series -/

/-- A tail bound for an almost surely finite `ℝ≥0∞`-valued variable under a finite measure. -/
theorem t4sp_exists_tail_small {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hfin : ∀ᵐ ω ∂μ, X ω < ⊤) {pb : ℝ} (hpb : 0 < pb) :
    ∃ M : ℕ, μ {ω | (M : ℝ≥0∞) < X ω} ≤ ENNReal.ofReal pb := by
  set X' := hX.mk X with hX'def
  have hX' : Measurable X' := hX.measurable_mk
  set A : ℕ → Set Ω := fun n => {ω | (n : ℝ≥0∞) < X' ω} with hAdef
  have hA : ∀ n, NullMeasurableSet (A n) μ := fun n =>
    (measurableSet_lt measurable_const hX').nullMeasurableSet
  have hanti : Antitone A := fun m n hmn ω hω => by
    change (m : ℝ≥0∞) < X' ω
    exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω
  have hfin' : ∀ᵐ ω ∂μ, X' ω < ⊤ := by
    filter_upwards [hfin, hX.ae_eq_mk] with ω h1 h2
    change hX.mk X ω < ⊤
    rwa [← h2]
  have hinter : μ (⋂ n, A n) = 0 := by
    rw [ae_iff] at hfin'
    refine measure_mono_null (fun ω hω => ?_) hfin'
    simp only [mem_iInter, hAdef, mem_ofPred_eq] at hω
    intro hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact lt_asymm hn (hω n)
  have ht := tendsto_measure_iInter_atTop hA hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at ht
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal pb := ENNReal.ofReal_pos.mpr hpb
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 _ hpos).exists
  refine ⟨n, ?_⟩
  have heq : {ω | (n : ℝ≥0∞) < X ω} =ᵐ[μ] A n := by
    filter_upwards [hX.ae_eq_mk] with ω hω
    change ((n : ℝ≥0∞) < X ω) = ((n : ℝ≥0∞) < hX.mk X ω)
    rw [hω]
  rw [measure_congr heq]
  exact hn.le

/-- **The base bound from the connectors** (abstract form). If almost surely the discounted series
`Σ q^k H_k` is finite and Lemma 13.36's connectors hold with costs `H_k` in the unit `1`, then for
every `pb > 0` some quantile `Hr` makes the contract fail with probability at most `pb`. -/
theorem t4sp_base_of_connectors {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (D E : Ω → ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (ε q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (Hj : ℕ → Ω → ℝ≥0∞)
    (hHm : AEMeasurable (S19.b2Discounted q Hj) μ)
    (hae : ∀ᵐ ω ∂μ, S19.b2Discounted q Hj ω < ⊤ ∧
      S19.B2ShellConnectors (D ω) (E ω) z R ε (ENNReal.ofReal 1) (fun j => Hj j ω))
    {pb : ℝ} (hpb : 0 < pb) :
    ∃ Hr : ℝ, μ {ω | ¬ S21BShellContract (D ω) (E ω) z R ε 1 q Hr} ≤ ENNReal.ofReal pb := by
  set G : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (q ^ k) with hGdef
  have hG : G < ⊤ := by
    have h1 : G = (1 - ENNReal.ofReal q)⁻¹ := by
      rw [hGdef, ← ENNReal.tsum_geometric]
      congr 1
      funext k
      exact ENNReal.ofReal_pow hq0 k
    rw [h1, ENNReal.inv_lt_top, tsub_pos_iff_lt]
    exact ENNReal.ofReal_lt_one.mpr hq1
  have hX : ∀ ω, ∑' k, ENNReal.ofReal (q ^ k) * (Hj k ω + 1) = S19.b2Discounted q Hj ω + G := by
    intro ω
    rw [S19.b2Discounted, hGdef, ← ENNReal.tsum_add]
    congr 1
    funext k
    ring
  obtain ⟨M, hM⟩ := t4sp_exists_tail_small μ (hHm.add aemeasurable_const)
    (by filter_upwards [hae] with ω hω; exact ENNReal.add_lt_top.mpr ⟨hω.1, hG⟩) hpb
  refine ⟨M, le_trans (measure_mono_ae ?_) hM⟩
  filter_upwards [hae] with ω hω hfail
  change (M : ℝ≥0∞) < S19.b2Discounted q Hj ω + G
  by_contra hle'
  have hle := not_lt.mp hle'
  apply hfail
  refine t4sp_shellContract_of_connectors one_pos hω.2 ?_
  rw [hX ω, ENNReal.ofReal_natCast]
  exact hle

/-! ### The named inputs: Lemma 13.36's open inputs at one configuration -/

/-- **Lemma 13.36's open inputs at the configuration `(z, ρ)`** for the canonical rule `Ecan`, verbatim
the hypotheses of `s19_lemma13_37_of_shellMesh` other than U8 (SV-19.13's mesh for the normalized radii
`r`, every geometric hypothesis of which is proved there): U3 (`S19.U3LocalReconstructionInput`: `Ecan`
is a jointly lower semicontinuous function of a measurable local coordinate with values in a Polish
space), (13.1) on the patch templates (`S19.SV13_2CoreConnectionInput`) and the deterministic-point
positive moment (`S19.SV13_3PointMomentInput`), all under the normalized law `normLGFLaw p.d`. -/
def T4ShellInputsAt (p : Parameters) (Ecan : Rule p) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ)
    (hr0 : 0 < r 0) (hmono : Monotone r) (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
    (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) : Prop :=
  (∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
      (_ : BorelSpace L) (loc : Distribution p.d → L) (Rl : L → ExtMetric (Space p.d)),
      S19.U3LocalReconstructionInput loc Rl (fun g => (Ecan g).toExtMetric)) ∧
  ∃ Y : ℕ × (Fin p.d → ℤ) → ℝ → Distribution p.d → ℝ≥0∞,
    S19.SV13_2CoreConnectionInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => S19.codeArm (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y ∧
    S19.SV13_3PointMomentInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (s19FamEd (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v => s19Aff z hρ.ne' (s19FamU' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v)))
      (fun j e g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inr e))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inr e)))

/-- **Named hypothesis of T4-ShellProb: Lemma 13.36's inputs for SOME admissible shell family inside
`(r₀, 15/4)`, at the single configuration `(z, ρ) = (0, 1)`.** Some normalized radii `r` (positive,
monotone, gaps `≥ a 2^{-j}` with `16 · 2^{-n₀} ≤ a`, all `> r₀` and `≤ Rb < 15/4`) carry the inputs
`T4ShellInputsAt` at centre `0` and scale `1`. By translation and scaling in law one configuration
suffices for every site and level. -/
def T4ShellLemma1336Inputs (p : Parameters) (Ecan : Rule p) (r₀ : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (a Rb : ℝ) (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a),
    (∀ j, r₀ < r j) ∧ (∀ j, r j ≤ Rb) ∧ Rb < 15 / 4 ∧
      T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ 0 one_pos

/-! ### The base configuration from Lemma 13.37 (S19) -/

/-- **The base bound** (centre `0`, scale `1`, unit `1`): from the named inputs, for every
`0 < c` there is an arm charge `ε > 0` (Lemma 13.37's, chosen after Lemma 13.36's `(p, B)`) such that
for every `pb > 0` some quantile `Hr` makes the contract of the shells `r_k` about `0` fail with
probability at most `pb`. The field unit `fieldUnit ξ Q g 1 0` is `1` almost surely (the field is
normalized, `g_1(0) = 0`). -/
theorem t4sp_base_bound (p : Parameters) (Ecan Dcomp : Rule p) {C : ℝ} (hC : 0 < C)
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hQ : 0 < Q p) (r : ℕ → ℝ) {a Rb : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hRb : ∀ j, r j ≤ Rb) (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
    (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)
    (hin : T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ 0 one_pos) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ pb : ℝ, 0 < pb → ∃ Hr : ℝ,
      normLGFLaw p.d {g | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric 0 r ε 1
        (ε / (c + ε)) Hr} ≤ ENNReal.ofReal pb := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨⟨L, _, _, _, _, loc, Rl, hU3⟩, Y, hcore, hpt⟩ := hin
  obtain ⟨pm, B, ε, hp, hp1, hB, hε, hsmall, -, -, hHm, -, hae⟩ :=
    s19_lemma13_37_of_shellMesh r n₀ hr0 hmono hRb hgap hn₀ p.dimension (normLGFLaw p.d) hnorm.1
      (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) ⟨hC, hEC⟩ loc Rl hU3
      p.ξ.2 hQ 0 one_pos Y hcore hpt hc
  refine ⟨ε, hε, fun pb hpb => ?_⟩
  have hq0 : 0 ≤ ε / (c + ε) := div_nonneg hε.le (by linarith)
  have hq1 : ε / (c + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr1 : (fun j => (1 : ℝ) * r j) = r := funext fun j => one_mul _
  refine t4sp_base_of_connectors (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
    (fun g => (Ecan g).toExtMetric) 0 r ε _ hq0 hq1 _ hHm ?_ hpb
  filter_upwards [hae, hnorm.2] with g hg hg0
  refine ⟨hg.1, ?_⟩
  have hunit : S19.fieldUnit p.ξ.1 (Q p) (id g) 1 0 = ENNReal.ofReal 1 := by
    have hg0' : sphereAvg g 1 0 = 0 := hg0
    simp only [S19.fieldUnit, id, hg0', mul_zero, Real.exp_zero, Real.one_rpow, mul_one]
  have h2 := hg.2.1
  rw [hunit, hr1] at h2
  exact h2

/-! ### The comparison constant is positive -/

/-- An almost sure comparison `E ≤ C D` of two separating metrics forces `C > 0`. -/
theorem t4sp_C_pos (p : Parameters) (Ecan Dcomp : Rule p) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) : 0 < C := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  by_contra hC
  have hC' : C ≤ 0 := not_lt.mp hC
  obtain ⟨g, hg⟩ := hEC.exists
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  set i : Fin p.d := ⟨0, hd⟩
  set y : Space p.d := EuclideanSpace.single i 1
  have hy : (0 : Space p.d) ≠ y := by
    intro h
    have := congrArg (fun v : Space p.d => v i) h
    simp [y] at this
  have h1 := hg 0 y
  rw [ENNReal.ofReal_of_nonpos hC', zero_mul, nonpos_iff_eq_zero,
    ExtMetric.eq_zero_iff] at h1
  exact hy h1

/-! ### T4-ShellProb -/

/-- **T4-ShellProb, uniform form.** Under the hypotheses of `t21r5_labelShellProb_holds`, for every
prescribed shortcut ratio `cR > 0` there are an arm charge `εA > 0` (Lemma 13.37's, `qR = εA/(cR+εA)`)
and strictly increasing relative radii `Rsh` in `(r₀, 15/4)`, fixed before the failure probability, such
that for every `pb > 0` one quantile `Hr` makes the thin-shell contract fail with probability at most
`pb` at every site `z` and level `j`. -/
theorem t21r5_labelShellProb_uniform (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {r₀ : ℝ} (hin : T4ShellLemma1336Inputs p Ecan r₀) {cR : ℝ} (hcR : 0 < cR) :
    ∃ (εA : ℝ) (Rsh : ℕ → ℝ), 0 < εA ∧ StrictMono Rsh ∧ (∀ k, r₀ < Rsh k ∧ Rsh k < 15 / 4) ∧
      ∀ pb : ℝ, 0 < pb → ∃ Hr : ℝ, ∀ (z : Space p.d) (j : ℤ),
        normLGFLaw p.d {g | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
          (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) (εA / (cR + εA)) Hr} ≤
          ENNReal.ofReal pb := by
  have hC : 0 < C := t4sp_C_pos p Ecan Dcomp hEC
  obtain ⟨r, a, Rb, n₀, hr0, hmono, hgap, hn₀, hr₀r, hRb, hRb15, hinAt⟩ := hin
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hn₀
  have hsm : StrictMono r := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have h1 := hgap j
    have h2 : 0 < a * (1 / 2 : ℝ) ^ j := by positivity
    linarith
  obtain ⟨ε, hε, hbase⟩ := t4sp_base_bound p Ecan Dcomp hC hEC hE.1 r n₀ hr0 hmono hRb hgap hn₀
    hinAt hcR
  refine ⟨ε, r, hε, hsm, fun k => ⟨hr₀r k, (hRb k).trans_lt hRb15⟩, fun pb hpb => ?_⟩
  obtain ⟨Hr, hHr⟩ := hbase pb hpb
  exact ⟨Hr, fun z j => (t4sp_shellFail_le_base p Dcomp Ecan hD hE r ε _ Hr z j).trans hHr⟩

/-- **T4-ShellProb: the label certificate's thin-shell clause holds with high probability**
(clause (b) of `T21R5LabelCert`, Lemmas 13.36–13.37 at a label). For strong rules `Ecan` (canonical)
and `Dcomp` (competitor) with almost surely `Ecan ≤ C · Dcomp`, every `r₀`, from the named hypothesis
`T4ShellLemma1336Inputs p Ecan r₀` (Lemma 13.36's inputs U3, (13.1), SV-13.3 at the one configuration
`(0, 1)` for an admissible shell family in `(r₀, 15/4)`): `T21R5LabelShellProb p Ecan Dcomp C r₀`.
The constants: `cR = C/2`, `εA` Lemma 13.37's arm charge for `c = cR`, `Rsh` the family's radii,
`Hr` a quantile of the almost surely finite discounted series of Lemma 13.36's shell costs. -/
theorem t21r5_labelShellProb_holds (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {r₀ : ℝ} (hin : T4ShellLemma1336Inputs p Ecan r₀) :
    T21R5LabelShellProb p Ecan Dcomp C r₀ := by
  have hC : 0 < C := t4sp_C_pos p Ecan Dcomp hEC
  obtain ⟨ε, Rsh, hε, hsm, hRsh, hprob⟩ :=
    t21r5_labelShellProb_uniform p Ecan Dcomp hE hD hEC hin (cR := C / 2) (by positivity)
  intro pb hpb
  obtain ⟨Hr, hHr⟩ := hprob pb hpb
  exact ⟨ε, C / 2, Hr, Rsh, hε, by positivity, by linarith, hsm, hRsh, hHr⟩

/-! ### An explicit admissible shell family for every `0 ≤ r₀ < 15/4` -/

/-- The gap constant `a = (15/4 − r₀)/4` of the explicit family. -/
def t4spA (r₀ : ℝ) : ℝ := (15 / 4 - r₀) / 4

/-- The explicit normalized shell radii `r_j = r₀ + 3a − 2a·2^{−j}` (from `r₀ + a` up to `r₀ + 3a`). -/
def t4spR (r₀ : ℝ) (j : ℕ) : ℝ := r₀ + 3 * t4spA r₀ - 2 * t4spA r₀ * (1 / 2 : ℝ) ^ j

/-- The explicit mesh depth `n₀ = ⌈16/a⌉`. -/
def t4spN (r₀ : ℝ) : ℕ := ⌈16 / t4spA r₀⌉₊

theorem t4spA_pos {r₀ : ℝ} (h : r₀ < 15 / 4) : 0 < t4spA r₀ := by
  unfold t4spA; linarith

theorem t4spR_pos {r₀ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < 15 / 4) : 0 < t4spR r₀ 0 := by
  have := t4spA_pos h
  simp only [t4spR, pow_zero, mul_one]
  linarith

theorem t4spR_mono {r₀ : ℝ} (h : r₀ < 15 / 4) : Monotone (t4spR r₀) := by
  intro m n hmn
  have ha := t4spA_pos h
  have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  unfold t4spR
  nlinarith

theorem t4spR_gap (r₀ : ℝ) (j : ℕ) :
    t4spA r₀ * (1 / 2 : ℝ) ^ j ≤ t4spR r₀ (j + 1) - t4spR r₀ j := by
  have : t4spR r₀ (j + 1) - t4spR r₀ j = t4spA r₀ * (1 / 2 : ℝ) ^ j := by
    unfold t4spR; rw [pow_succ]; ring
  rw [this]

theorem t4spN_spec {r₀ : ℝ} (h : r₀ < 15 / 4) : 16 * (1 / 2 : ℝ) ^ t4spN r₀ ≤ t4spA r₀ := by
  have ha := t4spA_pos h
  set n := t4spN r₀ with hn
  have h1 : 16 / t4spA r₀ ≤ n := Nat.le_ceil _
  have h2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : 16 ≤ n * t4spA r₀ := (div_le_iff₀ ha).mp h1
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  rw [one_div_pow, mul_one_div, div_le_iff₀ h4]
  nlinarith

theorem t4spR_gt {r₀ : ℝ} (h : r₀ < 15 / 4) (j : ℕ) : r₀ < t4spR r₀ j := by
  have ha := t4spA_pos h
  have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold t4spR
  nlinarith

theorem t4spR_le {r₀ : ℝ} (h : r₀ < 15 / 4) (j : ℕ) : t4spR r₀ j ≤ r₀ + 3 * t4spA r₀ := by
  have ha := t4spA_pos h
  have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  unfold t4spR
  nlinarith

theorem t4spRb_lt {r₀ : ℝ} (h : r₀ < 15 / 4) : r₀ + 3 * t4spA r₀ < 15 / 4 := by
  unfold t4spA; linarith

/-- **The geometric side of the named hypothesis is inhabited for every `0 ≤ r₀ < 15/4`**: the
explicit family `t4spR r₀` (gap constant `t4spA r₀`, depth `t4spN r₀`, bound `r₀ + 3a < 15/4`) is
admissible, so `T4ShellLemma1336Inputs p Ecan r₀` reduces to Lemma 13.36's inputs for this one family
at the configuration `(0, 1)`. -/
theorem t4sp_lemma1336Inputs_of_explicit (p : Parameters) (Ecan : Rule p) {r₀ : ℝ} (h0 : 0 ≤ r₀)
    (h : r₀ < 15 / 4)
    (hin : T4ShellInputsAt p Ecan (t4spR r₀) (t4spN r₀) (t4spR_pos h0 h) (t4spR_mono h)
      (t4spR_gap r₀) (t4spN_spec h) 0 one_pos) :
    T4ShellLemma1336Inputs p Ecan r₀ :=
  ⟨t4spR r₀, t4spA r₀, r₀ + 3 * t4spA r₀, t4spN r₀, t4spR_pos h0 h, t4spR_mono h, t4spR_gap r₀,
    t4spN_spec h, fun j => t4spR_gt h j, fun j => t4spR_le h j, t4spRb_lt h, hin⟩

/-! ### Consumer: T4-Chrono without its named hypothesis -/

/-- **T4-Chrono's clause (c) from Lemma 13.36's inputs** (`t21r5_labelChrono_prob` with its named
hypothesis `T21R5LabelShellProb` discharged by `t21r5_labelShellProb_holds`). -/
theorem t21r5_labelChrono_prob_of_inputs (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {r₀ : ℝ} (hin : T4ShellLemma1336Inputs p Ecan r₀)
    (prof : Space p.d → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 1 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < r₀)
    (hnn : ∀ y, 0 ≤ prof y) (hcont : Continuous prof)
    (hsupp : ∀ y, prof y ≠ 0 → ρ₁ ≤ cubicalRadius y ∧ cubicalRadius y ≤ ρ₂) :
    ∀ pc : ℝ, 0 < pc → ∃ c₁ b₀ ε₀ : ℝ, 0 ≤ c₁ ∧ c₁ < C ∧ 0 < b₀ ∧ 0 ≤ ε₀ ∧
      ∀ (z : Space p.d) (j : ℤ), normLGFLaw p.d {g | ¬ S20.ChronologicalContract
        (Ecan g).toExtMetric (Dcomp g).toExtMetric (fun _ => 1)
        (fun y => prof (((64 : ℝ) ^ j)⁻¹ • (y - z)))
        {y | (64 : ℝ) ^ j < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 15 / 4 * (64 : ℝ) ^ j}
        {y | cubicalRadius (y - z) < 4 * (64 : ℝ) ^ j} c₁ (b₀ * s21Unit p ((64 : ℝ) ^ j) z g)
        (ε₀ * s21Unit p ((64 : ℝ) ^ j) z g)} ≤ ENNReal.ofReal pc :=
  t21r5_labelChrono_prob p Ecan Dcomp hE hD hE.1 hEC
    (t21r5_labelShellProb_holds p Ecan Dcomp hE hD hEC hin) prof hρ₁ hρ₁₂ hρ₂ hnn hcont hsupp

/-- **The design instance** (`r₀ = 3`, QAUDIT-9 §G3): the shell hypothesis of
`t21r5_labelChrono_prob_design` from Lemma 13.36's inputs for the explicit family `t4spR 3`
(radii from `3 + 3/16` up to `3 + 9/16`). -/
theorem t21r5_labelShellProb_design (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hin : T4ShellInputsAt p Ecan (t4spR 3) (t4spN 3) (t4spR_pos (by norm_num) (by norm_num))
      (t4spR_mono (by norm_num)) (t4spR_gap 3) (t4spN_spec (by norm_num)) 0 one_pos) :
    T21R5LabelShellProb p Ecan Dcomp C 3 :=
  t21r5_labelShellProb_holds p Ecan Dcomp hE hD hEC
    (t4sp_lemma1336Inputs_of_explicit p Ecan (by norm_num) (by norm_num) hin)

end PositiveQMetric

#print axioms PositiveQMetric.t4sp_shellExcess_le_of_connectors
#print axioms PositiveQMetric.t4sp_shellContract_of_connectors
#print axioms PositiveQMetric.t4sp_shellExcess_le_of_similarity
#print axioms PositiveQMetric.t4sp_shellContract_of_similarity
#print axioms PositiveQMetric.t4sp_shellFail_le_base
#print axioms PositiveQMetric.t4sp_exists_tail_small
#print axioms PositiveQMetric.t4sp_base_of_connectors
#print axioms PositiveQMetric.t4sp_base_bound
#print axioms PositiveQMetric.t4sp_C_pos
#print axioms PositiveQMetric.t21r5_labelShellProb_uniform
#print axioms PositiveQMetric.t21r5_labelShellProb_holds
#print axioms PositiveQMetric.t4sp_lemma1336Inputs_of_explicit
#print axioms PositiveQMetric.t21r5_labelChrono_prob_of_inputs
#print axioms PositiveQMetric.t21r5_labelShellProb_design
