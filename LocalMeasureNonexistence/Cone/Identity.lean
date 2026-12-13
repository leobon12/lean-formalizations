import LocalMeasureNonexistence.Adm.Phi
import LocalMeasureNonexistence.Infra.LogIns

/-!
# CONE: the dilation identity (14) `m^{D*}_{Φ_{ω,c}}(A_n) = M(T^n(ω,c))` (packet P-LM-CONE)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 313–315: the exact identity (13)
`Φ_{ω,c}(e^{-1}x) + Q log(e^{-1}) = Φ_{T(ω,c)}(x)`; l. 317–320: `M(ω,c) = m^{D*}_{Φ_{ω,c}}(A)`, a measurable function;
l. 322–328: "Applying covariance to the countably many dilations `x ↦ e^{-n}x`, then Fubini in `c`, yields (14)
simultaneously outside one `ν`-null set"). Plan `planning/PACKETS-LM.md`, card CONE; the headline
`ae_annulus_eq_coneMass` is copied byte-for-byte from the normative probe `planning/drafts/PLAN-LM/Probe.lean`
(l. 345–353).

Graph nodes closed here (see the docstrings):
* `LM:eq13` — `ae_restrictOn_distAffine_Phi` ((13) itself) and `ae_restrictOn_distAffine_Phi_iterate` ((13) iterated
  `n` times, the form used in (14)).
* `LM:s4-M` — `measurable_coneMass`.
* `LM:eq14#dilation-covariance` — `ae_prod_gaussian_annulus_eq_coneMass` (contract GCR C4: for `c = C ∼ N(0,1)` on
  `P ⊗ N(0,1)`, not for fixed `c`).
* `LM:eq14` — the headline `ae_annulus_eq_coneMass`.

Route. (i) The cocycle `H_ω(e^{-1}·) = H_{θω} + Z(ω_0)` holds a.s. at every `θ^k ω` (`θ` preserves `μ^{⊗ℤ}`), so by
induction (HDLM `affineComp_affineComp`) `H_ω(e^{-n}·) = H_{θ^n ω} + ∑_{k<n} Z(ω_k)` for all `n`, a.s. (ii) With DIST
(`restrictOn_distAffine_restrictTo`, `affineComp_logIns`) this is (13) iterated: the field side of covariance (3) for
`f(x) = e^{-n}x` on `D*` is `Φ_{T^n(ω,c)}` for every `c`. (iii) Covariance (3) applies to `Φ_{·,C}` on `P ⊗ N(0,1)`
(ADM-PHI `isAdmissible_Phi`), for each `n`, with `A = A_0`, whose image under `x ↦ e^{-n}x` is `A_n`; countably many
`n`. (iv) `P ⊗ dc ≪ P ⊗ N(0,1)` (Mathlib `AbsolutelyContinuous.prod`, `gaussianReal_absolutelyContinuous'`), so the
`P ⊗ N(0,1)`-a.e. statement is `ν`-a.e. No Fubini and no measurability of the exceptional set are needed (SIMPLER than
the note's "Fubini in `c`"; the headline's `hm`, `hZ`, `hZlaw` are not used).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Cone

variable {d : ℕ}

/-! ### The shift and the skew product: iterates -/

/-- `(θ^n ω)_k = ω_{k+n}`. -/
theorem shiftZ_iterate_apply {E : Type*} (ω : ℤ → E) (n : ℕ) (k : ℤ) : shiftZ^[n] ω k = ω (k + n) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftZ, Nat.cast_succ]
    congr 1; ring

/-- `T^n(ω,c) = (θ^n ω, c + ∑_{k<n} Z(ω_k))` (LM (10)). -/
theorem skewT_iterate_eq {E : Type*} (Z : E → ℝ) (p : (ℤ → E) × ℝ) (n : ℕ) :
    (skewT Z)^[n] p = (shiftZ^[n] p.1, p.2 + ∑ k ∈ Finset.range n, Z (p.1 k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [skewT, Finset.sum_range_succ, shiftZ_iterate_apply, zero_add, add_assoc]

/-- The shift `θ` preserves `μ^{⊗ℤ}` (reindexing of `infinitePi` along `n ↦ n + 1`; Mathlib
`Measure.infinitePi_map_piCongrLeft`). -/
theorem measurePreserving_shiftZ_infinitePi {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (shiftZ : (ℤ → E) → ℤ → E) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => μ) := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => E) (fun _ : ℤ => μ) (Equiv.subRight (1 : ℤ))
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) (Equiv.subRight (1 : ℤ)) : (ℤ → E) → ℤ → E) =
      shiftZ := by
    funext ω n
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => E) (Equiv.subRight (1 : ℤ)) ω (n + 1)
    simpa [shiftZ] using this
  rw [hfun] at h
  exact ⟨measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1), h⟩

/-! ### The iterated scaling identity of the field -/

/-- The cocycle (5) along the orbit, iterated: if `H_{θ^k ω}(e^{-1}·) = H_{θ^{k+1} ω} + Z(ω_k)` for every `k`, then
`H_ω(e^{-n}·) = H_{θ^n ω} + ∑_{k<n} Z(ω_k)`. -/
theorem affineComp_exp_iterate {E : Type*} (Z : E → ℝ) (H : (ℤ → E) → DistRd d) (ω : ℤ → E)
    (h : ∀ k : ℕ, affineComp (Real.exp (-1)) 0 (H (shiftZ^[k] ω)) =
      addConst (H (shiftZ (shiftZ^[k] ω))) (Z ((shiftZ^[k] ω) 0))) (n : ℕ) :
    affineComp (Real.exp (-(n : ℝ))) 0 (H ω) = addConst (H (shiftZ^[n] ω)) (∑ k ∈ Finset.range n, Z (ω k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp (-(n : ℝ)) * Real.exp (-1) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have h0 : (0 : Rd d) = Real.exp (-(n : ℝ)) • (0 : Rd d) + 0 := by simp
    rw [he, h0, ← affineComp_affineComp, ih, affineComp_addConst (Real.exp_pos _), h n,
      addConst_addConst, Function.iterate_succ_apply', Finset.sum_range_succ, shiftZ_iterate_apply, zero_add,
      add_comm (Z (ω n))]

/-- A.s. form: the cocycle (5) gives `H_ω(e^{-n}·) = H_{θ^n ω} + ∑_{k<n} Z(ω_k)` for all `n`, outside one null set
(`θ^k` preserves `μ^{⊗ℤ}`, so (5) holds a.s. at every `θ^k ω`). -/
theorem ae_affineComp_exp_iterate {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (H : (ℤ → E) → DistRd d)
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ), ∀ n : ℕ,
      affineComp (Real.exp (-(n : ℝ))) 0 (H ω) = addConst (H (shiftZ^[n] ω)) (∑ k ∈ Finset.range n, Z (ω k)) := by
  have hall : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ), ∀ k : ℕ,
      affineComp (Real.exp (-1)) 0 (H (shiftZ^[k] ω)) =
        addConst (H (shiftZ (shiftZ^[k] ω))) (Z ((shiftZ^[k] ω) 0)) :=
    ae_all_iff.2 fun k => ((measurePreserving_shiftZ_infinitePi μ).iterate k).quasiMeasurePreserving.ae hcoc
  filter_upwards [hall] with ω hω n
  exact affineComp_exp_iterate Z H ω hω n

/-! ### The identity (13) on `D*` -/

/-- `(X + a + b) + (L + e) − e = X + (b + a) + L`. -/
theorem addConst_add_addConst_neg (X L : DistRd d) (a b e : ℝ) :
    addConst (addConst (addConst X a) b + addConst L e) (-e) = addConst X (b + a) + L := by
  ext φ
  simp only [addConst_apply, add_apply]
  ring

/-- Dilations `x ↦ r x` (`r > 0`) map `D*` into itself (LM l. 327–328: "every application of the axiom here is on the
punctured domain"). -/
theorem smul_mem_dstar (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : ∀ x ∈ (dstar hd).1, r • x + 0 ∈ (dstar hd).1 := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  show r • x + 0 ≠ 0
  rw [add_zero]
  exact smul_ne_zero hr.ne' hx0

/-- The field side of covariance (3) on `D*` for `f(x) = r x`: if `H_ω(r·) = H_{ω'} + s`, then
`Φ_{ω,c}(r·) + Q log r = Φ_{ω',c+s}` on `D*` (the logarithmic insertion cancels the drift `Q log r` exactly; DIST
`restrictOn_distAffine_restrictTo`, `affineComp_logIns`). -/
theorem restrictOn_distAffine_Phi (hd : 2 ≤ d) (Q : ℝ) {Ω : Type*} (H : Ω → DistRd d) {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ (dstar hd).1, r • x + 0 ∈ (dstar hd).1) {ω ω' : Ω} {s : ℝ}
    (hω : affineComp r 0 (H ω) = addConst (H ω') s) (c : ℝ) :
    restrictOn (V := (dstar hd).1) (U := preOpens r 0 (dstar hd).1) hf (distAffine hr.ne' 0 (Phi hd Q H (ω, c))) +
      Distribution.ofFun (dstar hd).1 (fun _ => Q * Real.log r) volume ⊤ = Phi hd Q H (ω', c + s) := by
  rw [Phi, Infra.restrictOn_distAffine_restrictTo hr, Phi]
  congr 1
  rw [affineComp_add, affineComp_addConst hr, hω, Infra.affineComp_logIns hd Q hr]
  have := addConst_add_addConst_neg (H ω') (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) s c
    (-(Q * Real.log r))
  rw [neg_neg] at this
  exact this

/-- **(13)** (`LM:eq13`, contract `lm.eq13`; LM l. 313–315: "The exact identity (5) gives
`Φ_{ω,c}(e^{-1}x) + Q log(e^{-1}) = Φ_{T(ω,c)}(x)`"): for a scale system with the cocycle (5), outside one
`μ^{⊗ℤ}`-null set of `ω`, for every `c`, the field side of covariance (3) on `D*` for `f(x) = e^{-1}x` is
`Φ_{T(ω,c)}`. -/
theorem ae_restrictOn_distAffine_Phi (hd : 2 ≤ d) (Q : ℝ) {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (Z : E → ℝ) (H : (ℤ → E) → DistRd d)
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ), ∀ (c : ℝ)
      (hf : ∀ x ∈ (dstar hd).1, Real.exp (-1) • x + 0 ∈ (dstar hd).1),
      restrictOn (V := (dstar hd).1) (U := preOpens (Real.exp (-1)) 0 (dstar hd).1) hf
          (distAffine (Real.exp_pos (-1)).ne' 0 (Phi hd Q H (ω, c))) +
        Distribution.ofFun (dstar hd).1 (fun _ => Q * Real.log (Real.exp (-1))) volume ⊤ =
        Phi hd Q H (skewT Z (ω, c)) := by
  filter_upwards [hcoc] with ω hω c hf
  exact restrictOn_distAffine_Phi hd Q H (Real.exp_pos (-1)) hf hω c

/-- **(13) iterated `n` times** (`LM:eq13`, the form used by `LM:eq14#dilation-covariance`; LM l. 322–325):
outside one `μ^{⊗ℤ}`-null set of `ω`, for all `n` and `c`, `Φ_{ω,c}(e^{-n}·) + Q log e^{-n} = Φ_{T^n(ω,c)}` on `D*`. -/
theorem ae_restrictOn_distAffine_Phi_iterate (hd : 2 ≤ d) (Q : ℝ) {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (Z : E → ℝ) (H : (ℤ → E) → DistRd d)
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ), ∀ (n : ℕ) (c : ℝ)
      (hf : ∀ x ∈ (dstar hd).1, Real.exp (-(n : ℝ)) • x + 0 ∈ (dstar hd).1),
      restrictOn (V := (dstar hd).1) (U := preOpens (Real.exp (-(n : ℝ))) 0 (dstar hd).1) hf
          (distAffine (Real.exp_pos (-(n : ℝ))).ne' 0 (Phi hd Q H (ω, c))) +
        Distribution.ofFun (dstar hd).1 (fun _ => Q * Real.log (Real.exp (-(n : ℝ)))) volume ⊤ =
        Phi hd Q H ((skewT Z)^[n] (ω, c)) := by
  filter_upwards [ae_affineComp_exp_iterate μ Z H hcoc] with ω hω n c hf
  rw [skewT_iterate_eq]
  exact restrictOn_distAffine_Phi hd Q H (Real.exp_pos _) hf (hω n) c

/-! ### The annuli and the mass function `M` -/

/-- `e^{-n} A = A_n` inside `D*` (LM l. 306). -/
theorem image_annulusSet (hd : 2 ≤ d) (n : ℕ)
    (hf : ∀ x ∈ (dstar hd).1, Real.exp (-(n : ℝ)) • x + 0 ∈ (dstar hd).1) :
    (fun x : (dstar hd).1 => (⟨Real.exp (-(n : ℝ)) • x.1 + 0, hf x.1 x.2⟩ : (dstar hd).1)) '' annulusSet hd 0 =
      annulusSet hd n := by
  have hr := Real.exp_pos (-(n : ℝ))
  have he : Real.exp (-(n : ℝ) - 1) = Real.exp (-(n : ℝ)) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  ext y
  simp only [annulusSet, mem_image, mem_ofPred_eq, Nat.cast_zero, neg_zero, zero_sub, Real.exp_zero]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    simp only [add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [he]
    exact ⟨mul_lt_mul_of_pos_left h1 hr, by simpa using mul_lt_mul_of_pos_left h2 hr⟩
  · rintro ⟨h1, h2⟩
    have hy0 : (y : Rd d) ≠ 0 := y.2
    refine ⟨⟨Real.exp (n : ℝ) • (y : Rd d), smul_ne_zero (Real.exp_pos _).ne' hy0⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [he] at h1
      have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (n : ℝ))
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := mul_lt_mul_of_pos_left h2 (Real.exp_pos (n : ℝ))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    · apply Subtype.ext
      simp only [add_zero, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- The annuli `A_n` are (open, hence) Borel subsets of `D*`. -/
theorem measurableSet_annulusSet (hd : 2 ≤ d) (n : ℕ) : MeasurableSet (annulusSet hd n) := by
  have hc : Continuous fun x : (dstar hd).1 => ‖(x : Rd d)‖ := continuous_norm.comp continuous_subtype_val
  exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet

/-- **`M` is measurable** (`LM:s4-M`, contract `lm.s4-M`; LM l. 317–320: "Define the measurable extended nonnegative
function `M(ω,c) = m^{D*}_{Φ_{ω,c}}(A)`"): from the measurability of `m^{D*}` (`hm`, `LM:A-measurable`), of
`(ω, c) ↦ Φ_{ω,c}` (ADM-PHI `measurable_Phi`, `LM:eq12`) and of `A`. -/
theorem measurable_coneMass (hd : 2 ≤ d) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (Q : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {H : Ω → DistRd d} (hH : Measurable H) :
    Measurable (coneMass hd m Q H) :=
  (Measure.measurable_coe (measurableSet_annulusSet hd 0)).comp ((hm _).comp (Adm.measurable_Phi hd Q hH))

/-! ### (14) -/

/-- **Covariance on `D*` for the dilations `x ↦ e^{-n}x`** (`LM:eq14#dilation-covariance`, contract
`lm.eq14#dilation-covariance`; LM l. 322–328), in the form of contract GCR C4: for `c = C ∼ N(0,1)` independent of the
scale system, i.e. on `P ⊗ N(0,1)` (where `Φ_{·,C}` is admissible on `D*`, ADM-PHI `isAdmissible_Phi`), not for fixed
`c`; simultaneously for all `n` (countably many applications of (3), with `A = A_0` and (13) iterated). -/
theorem ae_prod_gaussian_annulus_eq_coneMass (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d)
    (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (H : (ℤ → E) → DistRd d)
    (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0))) :
    ∀ᵐ p ∂((Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1)), ∀ n : ℕ,
      m (dstar hd) (Phi hd Q H p) (annulusSet hd n) = coneMass hd m Q H ((skewT Z)^[n] p) := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ => μ with hP
  have hadm := Adm.isAdmissible_Phi hd Q P H hH
  have hgood := Measure.quasiMeasurePreserving_fst (μ := P) (ν := gaussianReal 0 1).ae
    (ae_restrictOn_distAffine_Phi_iterate hd Q μ Z H hcoc)
  have hcovn : ∀ n : ℕ, ∀ᵐ p ∂(P.prod (gaussianReal 0 1)), ∀ A : Set (dstar hd).1, MeasurableSet A →
      m (dstar hd) (restrictOn (V := (dstar hd).1) (U := preOpens (Real.exp (-(n : ℝ))) 0 (dstar hd).1)
          (smul_mem_dstar hd (Real.exp_pos _)) (distAffine (Real.exp_pos (-(n : ℝ))).ne' 0 (Phi hd Q H p)) +
          Distribution.ofFun (dstar hd).1 (fun _ => Q * Real.log (Real.exp (-(n : ℝ)))) volume ⊤) A =
        m (dstar hd) (Phi hd Q H p)
          ((fun x : (dstar hd).1 => (⟨Real.exp (-(n : ℝ)) • x.1 + 0, smul_mem_dstar hd (Real.exp_pos _) x.1 x.2⟩ :
            (dstar hd).1)) '' A) :=
    fun n => hcov (dstar hd) (P.prod (gaussianReal 0 1)) (Phi hd Q H) hadm (dstar hd) 0 (Real.exp (-(n : ℝ)))
      (Real.exp_pos _) (smul_mem_dstar hd (Real.exp_pos _))
  filter_upwards [hgood, ae_all_iff.2 hcovn] with p hp hc n
  obtain ⟨ω, c⟩ := p
  have h1 := hc n (annulusSet hd 0) (measurableSet_annulusSet hd 0)
  rw [image_annulusSet hd n, hp n c (smul_mem_dstar hd (Real.exp_pos _))] at h1
  exact h1.symm

/-- **CONE headline, (14)** (`LM:eq14`, contract `lm.eq14`; LM l. 322–328: "`m^{D*}_{Φ_{ω,c}}(A_n) = M(T^n(ω,c))`,
`n ≥ 0`, simultaneously outside one `ν`-null set"): for every scale system (iid marks `μ`, a whole-space LGF `H` with the
cocycle (5)), `ν = P ⊗ dc`-a.e., for all `n`. From `ae_prod_gaussian_annulus_eq_coneMass` and `P ⊗ dc ≪ P ⊗ N(0,1)`
(GCR C4: `N(0,1) ∼ Leb`); `hm`, `hZ`, `hZlaw` are not needed. -/
theorem ae_annulus_eq_coneMass (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) (H : (ℤ → E) → DistRd d)
    (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0))) :
    ∀ᵐ p ∂(scaleNu μ), ∀ n : ℕ,
      m (dstar hd) (Phi hd Q H p) (annulusSet hd n) = coneMass hd m Q H ((skewT Z)^[n] p) := by
  have hac : scaleNu μ ≪ (Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1) :=
    (Measure.AbsolutelyContinuous.refl _).prod (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  exact hac.ae_le (ae_prod_gaussian_annulus_eq_coneMass hd Q m hcov μ Z H hH hcoc)

end LocalMeasureNonexistence.Cone
