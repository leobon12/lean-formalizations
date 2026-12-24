import AlmostSureLFPP.SkelVocC
import NonposCharge.Proofs.S09StaA

/-!
# C3 (`d ≥ 3`), part 1: the package is stable under a bounded change of the field on `Q_3`

`T = pathMet ψ φ`, `T' = pathMet ψ φ'` with `|ψφ - ψφ'| ≤ b` on `Q_3(0)`. All curves in the events `PkgEv`, `NearPkg` stay in `Q_3(0)`, so the constants change by the factor `e^{2b}` at most.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Pfa
open AlmostSureLFPP.Skel
variable {d : ℕ} {ψ b : ℝ} {φ φ' : C(Space d, ℝ)}

/-- the length of a curve in `U` sees the field on `U` only -/
theorem len_le {U : Set (Space d)} (h : ∀ x ∈ U, ψ * φ' x ≤ ψ * φ x + b) {P : ℝ → Space d} {s t : ℝ} (hP : (pathMet ψ φ).IsCurve P s t) (hU : MapsTo P (Icc s t) U) :
    (pathMet ψ φ').len P s t ≤ ENNReal.ofReal (Real.exp b) * (pathMet ψ φ).len P s t := by
  have hc := ((pathMet_isCurve_iff ψ φ P s t).1 hP).2
  rw [pathMet_len ψ φ' hc, pathMet_len ψ φ hc]
  refine HigherDimLQGMetric.partitionSup_le fun p => ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (HigherDimLQGMetric.le_partitionSup p))
  rw [HigherDimLQGMetric.IccPartition.sum, HigherDimLQGMetric.IccPartition.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have hi := Finset.mem_range.1 hi
  simp only [HigherDimLQGMetric.infAlong, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos b)).ne' ENNReal.ofReal_ne_top]
  refine iInf₂_mono fun u hu => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos b).le, expW, expW, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [h (P u) (hU ⟨(p.mem_Icc hi.le).1.trans hu.1, hu.2.trans (p.mem_Icc hi).2⟩)]))

theorem curve_iff {P : ℝ → Space d} {s t : ℝ} : (pathMet ψ φ').IsCurve P s t ↔ (pathMet ψ φ).IsCurve P s t := by
  rw [pathMet_isCurve_iff, pathMet_isCurve_iff]

theorem intDist_le {U : Set (Space d)} (h : ∀ x ∈ U, ψ * φ' x ≤ ψ * φ x + b) (x y : Space d) :
    intDist (pathMet ψ φ') U x y ≤ ENNReal.ofReal (Real.exp b) * intDist (pathMet ψ φ) U x y := by
  have h0 : ENNReal.ofReal (Real.exp b) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos b)).ne'
  rw [mul_comm, ← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨l, P, hl, hPU, e0, e1, hlc, hlip⟩ := exists_unit_path hc
  have hPl := lip_iff.2 hlip
  have hP : (pathMet ψ φ).IsCurve P 0 l := ⟨hl, hPl.continuousOn⟩
  have hlen : (pathMet ψ φ).len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hPl
  rw [ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top, mul_comm]
  calc intDist (pathMet ψ φ') U x y ≤ (pathMet ψ φ').len P 0 l := by rw [← e0, ← e1]; exact Proofs.intDist_le_len (curve_iff.2 hP) hPU
    _ ≤ ENNReal.ofReal (Real.exp b) * (pathMet ψ φ).len P 0 l := len_le h hP hPU
    _ ≤ ENNReal.ofReal (Real.exp b) * c := mul_le_mul' le_rfl (hlen.trans hlc.le)

theorem intSetDist_le {U : Set (Space d)} (h : ∀ x ∈ U, ψ * φ' x ≤ ψ * φ x + b) (A B : Set (Space d)) :
    intSetDist (pathMet ψ φ') U A B ≤ ENNReal.ofReal (Real.exp b) * intSetDist (pathMet ψ φ) U A B := by
  have h0 : ENNReal.ofReal (Real.exp b) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos b)).ne'
  simp only [intSetDist, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => intDist_le h x y

/-- `F'` is `F` up to the factor `e^b` on `Q_3(0)`, in one direction for lengths and in the other for distances -/
structure Rel (b : ℝ) (F F' : ExtMetric (Space d)) : Prop where
  nonneg : 0 ≤ b
  curve : ∀ (P : ℝ → Space d) (s t : ℝ), MapsTo P (Icc s t) (cbox 0 3) → F'.IsCurve P s t → F'.len P s t ≠ ∞ → F.IsCurve P s t ∧ F.len P s t ≤ ENNReal.ofReal (Real.exp b) * F'.len P s t
  dist : ∀ U A B : Set (Space d), U ⊆ cbox 0 3 → intSetDist F' U A B ≤ ENNReal.ofReal (Real.exp b) * intSetDist F U A B

theorem one_le_exp (hb : 0 ≤ b) : 1 ≤ ENNReal.ofReal (Real.exp b) := ENNReal.one_le_ofReal.2 (Real.one_le_exp hb)

theorem Rel.refl (hb : 0 ≤ b) (F : ExtMetric (Space d)) : Rel b F F :=
  ⟨hb, fun _ _ _ _ h _ => ⟨h, le_mul_of_one_le_left zero_le (one_le_exp hb)⟩, fun _ _ _ _ => le_mul_of_one_le_left zero_le (one_le_exp hb)⟩

theorem rel_of (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x - ψ * φ' x| ≤ b) : Rel b (pathMet ψ φ) (pathMet ψ φ') where
  nonneg := (abs_nonneg _).trans (h 0 fun i => by simp)
  curve P s t hU hP _ := ⟨curve_iff.1 hP, len_le (fun x hx => by linarith [(abs_le.1 (h x hx)).2]) hP hU⟩
  dist U A B hU := intSetDist_le (fun x hx => by linarith [(abs_le.1 (h x (hU hx))).1]) A B

theorem shl_sub : shl (0 : Space d) 1 ⊆ cbox 0 3 := fun x hx i => (hx.1 i).trans (by norm_num)

theorem buf_sub : buf (0 : Space d) 1 ⊆ cbox 0 3 := fun x hx i => (hx.1 i).le.trans (by norm_num)

variable {F F' G G' : ExtMetric (Space d)}

theorem Rel.arm (h : Rel b F F') {P : ℝ → Space d} {s t : ℝ} (hP : IsArm F' 0 1 P s t) : IsArm F 0 1 P s t ∧ F.len P s t ≤ ENNReal.ofReal (Real.exp b) * F'.len P s t := by
  obtain ⟨h1, h2⟩ := h.curve P s t (fun u hu => shl_sub (hP.mapsTo hu)) hP.curve hP.finite
  exact ⟨⟨⟨h1, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP.finite) h2, hP.mapsTo⟩, hP.left, hP.right⟩, h2⟩

theorem scale {x x' l₁ l₂ m₁ m₂ : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (h : x' ≤ ENNReal.ofReal (Real.exp b) * x) (hx : x ≤ ENNReal.ofReal C * (l₁ + l₂)) (h1 : l₁ ≤ ENNReal.ofReal (Real.exp b) * m₁)
    (h2 : l₂ ≤ ENNReal.ofReal (Real.exp b) * m₂) : x' ≤ ENNReal.ofReal (C * Real.exp (2 * b)) * (m₁ + m₂) := by
  calc x' ≤ ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp b) * m₁ + ENNReal.ofReal (Real.exp b) * m₂)) := by
        refine h.trans (mul_le_mul_right (hx.trans (mul_le_mul_right (add_le_add h1 h2) _)) _)
    _ = _ := by
        rw [two_mul, Real.exp_add, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (Real.exp_pos b).le]; ring

theorem Rel.contact {C : ℝ} (hC : 0 ≤ C) (h : Rel b F F') (hF : Contact F 0 1 C) : Contact F' 0 1 (C * Real.exp (2 * b)) := fun _ _ _ _ _ _ h1 h2 =>
  scale hC (h.dist _ _ _ buf_sub) (hF _ _ _ _ _ _ (h.arm h1).1 (h.arm h2).1) (h.arm h1).2 (h.arm h2).2

theorem Rel.near {C δ : ℝ} (hC : 0 ≤ C) (h : Rel b F F') (h' : Rel b G G') (hF : NearContact F G C δ) : NearContact F' G' (C * Real.exp (2 * b)) δ := fun _ _ _ _ _ _ h1 h2 =>
  scale hC (h'.dist _ _ _ buf_sub) (hF _ _ _ _ _ _ (h.arm h1).1 (h'.arm h2).1) (h'.arm h2).2 (h.arm h1).2

theorem Rel.mixed {C ρ : ℝ} (hC : 0 ≤ C) (h : Rel b F F') (h' : Rel b G G') (hF : MixedContact F G 1 0 1 C ρ) : MixedContact F' G' 1 0 1 (C * Real.exp (2 * b)) ρ := fun _ _ _ _ _ _ h1 h2 => by
  have h3 := hF _ _ _ _ _ _ (h.arm h1).1 (h'.arm h2).1
  rw [ENNReal.ofReal_one, one_mul] at h3 ⊢
  exact scale hC (h'.dist _ _ _ buf_sub) h3 (h'.arm h2).2 (h.arm h1).2

theorem Rel.upper {C : ℝ} (hC : 0 ≤ C) (h : Rel b F F') {U A B : Set (Space d)} (hU : U ⊆ cbox 0 3) (hF : intSetDist F U A B ≤ ENNReal.ofReal C) : intSetDist F' U A B ≤ ENNReal.ofReal (C * Real.exp (2 * b)) := by
  refine (h.dist U A B hU).trans ((mul_le_mul_right hF _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos b).le, mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h.nonneg])) hC)

theorem Rel.lower {C : ℝ} (hC : 0 < C) (h : Rel b F' F) {U A B : Set (Space d)} (hU : U ⊆ cbox 0 3) (hF : ENNReal.ofReal C⁻¹ ≤ intSetDist F U A B) : ENNReal.ofReal (C * Real.exp (2 * b))⁻¹ ≤ intSetDist F' U A B := by
  have h1 := hF.trans (h.dist U A B hU)
  calc ENNReal.ofReal (C * Real.exp (2 * b))⁻¹ ≤ ENNReal.ofReal (Real.exp b)⁻¹ * ENNReal.ofReal C⁻¹ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv, mul_comm]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith [h.nonneg]))) (inv_nonneg.2 hC.le))
    _ ≤ ENNReal.ofReal (Real.exp b)⁻¹ * (ENNReal.ofReal (Real.exp b) * intSetDist F' U A B) := mul_le_mul_right h1 _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (Real.exp_pos b).ne', ENNReal.ofReal_one, one_mul]

theorem Rel.half {C : ℝ} (hC : 0 < C) (h : Rel b F F') (h' : Rel b F' F) (hF : Half F C) : Half F' (C * Real.exp (2 * b)) :=
  ⟨h'.lower hC shl_sub hF.1, h.upper hC.le shl_sub hF.2, fun w hw w' hw' => h.upper hC.le buf_sub (hF.3 w hw w' hw'), h.contact hC.le hF.4⟩

/-- **the package under a change of the field by `≤ b` on `Q_3`** -/
theorem pkgEv_of (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x - ψ * φ' x| ≤ b) {D : ExtMetric (Space d)} {Λ ρ : ℝ} (hΛ : 0 < Λ) (hP : PkgEv D (pathMet ψ φ) Λ ρ) : PkgEv D (pathMet ψ φ') (Λ * Real.exp (2 * b)) ρ := by
  have h1 := rel_of h
  have h2 : Rel b (pathMet ψ φ') (pathMet ψ φ) := rel_of fun x hx => by rw [abs_sub_comm]; exact h x hx
  have h3 := Rel.refl h1.nonneg D
  exact ⟨h3.half hΛ h3 hP.half_D, h1.half hΛ h2 hP.half_T, h3.mixed hΛ.le h1 hP.toT, h1.mixed hΛ.le h3 hP.toD⟩

/-- **the scale-free package under a change of the field by `≤ b` on `Q_3`** -/
theorem nearPkg_of (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x - ψ * φ' x| ≤ b) {D : ExtMetric (Space d)} {C δ : ℝ} (hC : 0 < C) (hP : NearPkg D (pathMet ψ φ) C δ) : NearPkg D (pathMet ψ φ') (C * Real.exp (2 * b)) δ := by
  have h1 := rel_of h
  have h2 : Rel b (pathMet ψ φ') (pathMet ψ φ) := rel_of fun x hx => by rw [abs_sub_comm]; exact h x hx
  have h3 := Rel.refl h1.nonneg D
  exact ⟨h3.half hC h3 hP.half_D, h2.lower hC shl_sub hP.cross_lower, h1.upper hC.le shl_sub hP.cross_upper, fun w hw w' hw' => h1.upper hC.le buf_sub (hP.solid w hw w' hw'), h1.near hC.le h1 hP.tt, h3.near hC.le h1 hP.dt, h1.near hC.le h3 hP.td⟩

end AlmostSureLFPP.Pfa
