import AlmostSureLFPP.LczReg
import AlmostSureLFPP.SkelB2

/-!
# C3 (`d = 2`), part 1: the package under a bounded change of the metric near `A_1(0)`

`Bi l S F G`: the curves of finite length in `S` are the same for `F` and `G`, and the lengths differ by factors `≤ l`. All parts of the package on `A_1(0)` are about curves in the buffer, so they pass from `F` to `G` with the constant `l²Λ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb
variable {d : ℕ}

/-- a finite curve in `S` for `F` is one for `G`, at most `l` times as long -/
def Dst (l : ℝ) (S : Set (Space d)) (F G : ExtMetric (Space d)) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F S P a b → FinCurve G S P a b ∧ G.len P a b ≤ ENNReal.ofReal l * F.len P a b

/-- both directions -/
def Bi (l : ℝ) (S : Set (Space d)) (F G : ExtMetric (Space d)) : Prop := Dst l S F G ∧ Dst l S G F

variable {l : ℝ} {S : Set (Space d)} {F G H : ExtMetric (Space d)}

theorem Bi.symm (h : Bi l S F G) : Bi l S G F := ⟨h.2, h.1⟩

theorem Dst.trans {l' : ℝ} (hl' : 0 ≤ l') (h : Dst l S F G) (h' : Dst l' S G H) : Dst (l' * l) S F H := fun P a b hP => by
  obtain ⟨h1, h2⟩ := h P a b hP
  obtain ⟨h3, h4⟩ := h' P a b h1
  refine ⟨h3, h4.trans ((mul_le_mul_right h2 _).trans (le_of_eq ?_))⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul hl']

theorem Bi.trans {l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (h : Bi l S F G) (h' : Bi l' S G H) : Bi (l * l') S F H :=
  ⟨mul_comm l' l ▸ h.1.trans hl' h'.1, h'.2.trans hl h.2⟩

theorem Bi.mono {l' : ℝ} (h : Bi l S F G) (hl : l ≤ l') : Bi l' S F G :=
  ⟨fun P a b hP => ⟨(h.1 P a b hP).1, (h.1 P a b hP).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _)⟩, fun P a b hP => ⟨(h.2 P a b hP).1, (h.2 P a b hP).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _)⟩⟩

/-- path metrics of two functions which are close on `S` -/
theorem dst_path {ψ η : ℝ} (hψ : 0 < ψ) {φ φ' : C(Space d, ℝ)} (h : ∀ x ∈ S, φ' x - φ x ≤ η) : Dst (Real.exp (ψ * η)) S (pathMet ψ φ) (pathMet ψ φ') := fun P a b hP => by
  have e0 : pathMet ψ φ = Lcz.W ψ (pathMet ψ φ) 0 := (Lcz.W_zero (pathMet_isLocallyRegular ψ φ)).symm
  have e1 : pathMet ψ φ' = Lcz.W ψ (pathMet ψ φ) (φ' - φ) := by rw [← Lcz.pathMet_W, add_sub_cancel]
  have h1 := Lcz.len_change hψ (pathMet_isLocallyRegular ψ φ) 0 (φ' - φ) (S := S) (P := P) (a := a) (b := b) (η := η) (e0 ▸ hP) fun x hx => by simpa using h x hx
  rw [← e0, ← e1] at h1
  exact h1

theorem bi_path {ψ η : ℝ} (hψ : 0 < ψ) {φ φ' : C(Space d, ℝ)} (h : ∀ x ∈ S, |φ' x - φ x| ≤ η) : Bi (Real.exp (ψ * η)) S (pathMet ψ φ) (pathMet ψ φ') :=
  ⟨dst_path hψ fun x hx => (abs_le.1 (h x hx)).2, dst_path hψ fun x hx => by linarith [(abs_le.1 (h x hx)).1]⟩

theorem Dst.sub {U : Set (Space d)} (h : Dst l S F G) (hU : U ⊆ S) : Dst l U F G := fun P a b hP =>
  let h1 := h P a b ⟨hP.1, hP.2, fun _ ht => hU (hP.3 ht)⟩
  ⟨⟨h1.1.1, h1.1.2, hP.3⟩, h1.2⟩

theorem Dst.intDist (hl : 0 < l) (h : Dst l S F G) (x y : Space d) : NonposCharge.intDist G S x y ≤ ENNReal.ofReal l * NonposCharge.intDist F S x y := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  rw [mul_comm, ← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨t, P, ht, hS, e0, e1, htc, hlip⟩ := exists_unit_path hc
  have hP : F.IsCurve P 0 t := ⟨ht, (lip_iff.2 hlip).continuousOn⟩
  have hlen : F.len P 0 t ≤ c := (len_le_of_lip (lip_iff.2 hlip)).trans (by simpa using htc.le)
  have hfin : F.len P 0 t ≠ ∞ := ((len_le_of_lip (lip_iff.2 hlip)).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨h1, h2⟩ := h P 0 t ⟨hP, hfin, hS⟩
  rw [ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top, mul_comm]
  have h3 := NonposCharge.Proofs.intDist_le_len h1.1 h1.3
  rw [e0, e1] at h3
  exact h3.trans (h2.trans (mul_le_mul_right hlen _))

theorem Dst.intSetDist (hl : 0 < l) (h : Dst l S F G) (A B : Set (Space d)) : intSetDist G S A B ≤ ENNReal.ofReal l * NonposCharge.intSetDist F S A B := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  simp only [NonposCharge.intSetDist, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => h.intDist hl x y

theorem Dst.arm (h : Dst l (buf 0 1) F G) {P : ℝ → Space d} {a b : ℝ} (hP : IsArm F 0 1 P a b) : IsArm G 0 1 P a b ∧ G.len P a b ≤ ENNReal.ofReal l * F.len P a b := by
  obtain ⟨h1, h2⟩ := h.sub (shl_subset_buf 0 one_pos) P a b hP.1
  exact ⟨⟨h1, hP.2, hP.3⟩, h2⟩

private theorem mul_two (hl : 1 ≤ l) {C : ℝ} (hC : 0 ≤ C) (x : ℝ≥0∞) : ENNReal.ofReal l * (ENNReal.ofReal C * (ENNReal.ofReal l * x)) = ENNReal.ofReal (l ^ 2 * C) * x := by
  have h0 : 0 ≤ l := by linarith
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

private theorem one_two (hl : 1 ≤ l) {C : ℝ} (hC : 0 ≤ C) : ENNReal.ofReal l * ENNReal.ofReal C ≤ ENNReal.ofReal (l ^ 2 * C) := by
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by nlinarith) hC)

private theorem le_two (hl : 1 ≤ l) {C : ℝ} (hC : 0 ≤ C) (x : ℝ≥0∞) : ENNReal.ofReal C * (ENNReal.ofReal l * x) ≤ ENNReal.ofReal (l ^ 2 * C) * x := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hC (sub_nonneg.2 hl)])) _

private theorem self_two (hl : 1 ≤ l) (x : ℝ≥0∞) : x ≤ ENNReal.ofReal l * x := le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hl)

/-- joining, any pair of metrics: the metric which measures the connection is changed -/
theorem join_change (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C : ℝ} (hC : 0 ≤ C) {X Y : ℝ≥0∞} {X' : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal l * X') {A B : Set (Space d)}
    (H : NonposCharge.intSetDist F (buf 0 1) A B ≤ ENNReal.ofReal C * (X + Y)) : NonposCharge.intSetDist G (buf 0 1) A B ≤ ENNReal.ofReal (l ^ 2 * C) * (X' + Y) := by
  refine (h.1.intSetDist (by linarith) A B).trans ((mul_le_mul_right (H.trans (mul_le_mul_right (add_le_add hX (self_two hl Y)) _)) _).trans (le_of_eq ?_))
  rw [← mul_add, mul_two hl hC]

theorem contact_change (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C : ℝ} (hC : 0 ≤ C) (H : Contact F 0 1 C) : Contact G 0 1 (l ^ 2 * C) := fun P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ => by
  obtain ⟨h3, h4⟩ := h.2.arm h₁
  obtain ⟨h5, h6⟩ := h.2.arm h₂
  refine (h.1.intSetDist (by linarith) _ _).trans ((mul_le_mul_right ((H _ _ _ _ _ _ h3 h5).trans (mul_le_mul_right (add_le_add h4 h6) _)) _).trans (le_of_eq ?_))
  rw [← mul_add, mul_two hl hC]

/-- the connection is measured by `G` -/
theorem mixed_change (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C ρ : ℝ} (hC : 0 ≤ C) (hm : MixedContact H F 1 0 1 C ρ) : MixedContact H G 1 0 1 (l ^ 2 * C) ρ := fun P a b A a' b' hP hA => by
  obtain ⟨h3, h4⟩ := h.2.arm hA
  exact join_change hl h hC h4 (hm _ _ _ _ _ _ hP h3)

/-- the target arm is measured by `G` -/
theorem mixed_change' (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C ρ : ℝ} (hC : 0 ≤ C) (hm : MixedContact F H 1 0 1 C ρ) : MixedContact G H 1 0 1 (l ^ 2 * C) ρ := fun P a b A a' b' hP hA => by
  obtain ⟨h3, h4⟩ := h.2.arm hP
  refine (hm _ _ _ _ _ _ h3 hA).trans (le_trans ?_ (le_two hl hC _))
  rw [ENNReal.ofReal_one, one_mul, one_mul]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  exact add_le_add (self_two hl _) h4

theorem inv_change (hl : 1 ≤ l) {C : ℝ} (hC : 0 < C) {x y : ℝ≥0∞} (h : ENNReal.ofReal C⁻¹ ≤ x) (hxy : x ≤ ENNReal.ofReal l * y) : ENNReal.ofReal (l ^ 2 * C)⁻¹ ≤ y := by
  have h0 : 0 < l := by linarith
  have h1 : ENNReal.ofReal l⁻¹ * ENNReal.ofReal C⁻¹ ≤ y := by
    refine (mul_le_mul_right (h.trans hxy) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]
  refine le_trans ?_ h1
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_inv]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith) hC.le))

theorem half_change (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C : ℝ} (hC : 0 < C) (H : Half F C) : Half G (l ^ 2 * C) where
  cross_lower := inv_change hl hC H.1 ((h.2.sub (shl_subset_buf 0 one_pos)).intSetDist (by linarith) _ _)
  cross_upper := ((h.1.sub (shl_subset_buf 0 one_pos)).intSetDist (by linarith) _ _).trans ((mul_le_mul_right H.2 _).trans (one_two hl hC.le))
  solid w hw w' hw' := (h.1.intSetDist (by linarith) _ _).trans ((mul_le_mul_right (H.3 w hw w' hw') _).trans (one_two hl hC.le))
  contact := contact_change hl h hC.le H.4

/-- **the package under a change of `T`** -/
theorem pkg_change {D : ExtMetric (Space d)} (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C ρ : ℝ} (hC : 0 < C) (H : PkgEv D F C ρ) : PkgEv D G (l ^ 2 * C) ρ where
  half_D := H.half_D.mono hC (le_mul_of_one_le_left hC.le (by nlinarith))
  half_T := half_change hl h hC H.half_T
  toT := mixed_change hl h hC.le H.toT
  toD := mixed_change' hl h hC.le H.toD

/-- **the package without scale under a change of `T`** -/
theorem near_change {D : ExtMetric (Space d)} (hl : 1 ≤ l) (h : Bi l (buf 0 1) F G) {C δ : ℝ} (hC : 0 < C) (H : NearPkg D F C δ) : NearPkg D G (l ^ 2 * C) δ where
  half_D := H.half_D.mono hC (le_mul_of_one_le_left hC.le (by nlinarith))
  cross_lower := inv_change hl hC H.2 ((h.2.sub (shl_subset_buf 0 one_pos)).intSetDist (by linarith) _ _)
  cross_upper := ((h.1.sub (shl_subset_buf 0 one_pos)).intSetDist (by linarith) _ _).trans ((mul_le_mul_right H.3 _).trans (one_two hl hC.le))
  solid w hw w' hw' := (h.1.intSetDist (by linarith) _ _).trans ((mul_le_mul_right (H.4 w hw w' hw') _).trans (one_two hl hC.le))
  tt P a b A a' b' hP hA := by
    obtain ⟨h3, h4⟩ := h.2.arm hP
    obtain ⟨h5, h6⟩ := h.2.arm hA
    refine (h.1.intSetDist (by linarith) _ _).trans ((mul_le_mul_right ((H.5 _ _ _ _ _ _ h3 h5).trans (mul_le_mul_right (add_le_add h6 h4) _)) _).trans (le_of_eq ?_))
    rw [← mul_add, mul_two hl hC.le]
  dt P a b A a' b' hP hA := by
    obtain ⟨h5, h6⟩ := h.2.arm hA
    exact join_change hl h hC.le h6 (H.6 _ _ _ _ _ _ hP h5)
  td P a b A a' b' hP hA := by
    obtain ⟨h3, h4⟩ := h.2.arm hP
    refine (H.7 _ _ _ _ _ _ h3 hA).trans (le_trans ?_ (le_two hl hC.le _))
    refine mul_le_mul_right ?_ _
    rw [mul_add]
    exact add_le_add (self_two hl _) h4

theorem near_mono {D : ExtMetric (Space d)} {C C' δ : ℝ} (h : NearPkg D F C δ) (h0 : 0 < C) (hC : C ≤ C') : NearPkg D F C' δ where
  half_D := h.1.mono h0 hC
  cross_lower := (ENNReal.ofReal_le_ofReal (inv_anti₀ h0 hC)).trans h.2
  cross_upper := h.3.trans (ENNReal.ofReal_le_ofReal hC)
  solid w hw w' hw' := (h.4 w hw w' hw').trans (ENNReal.ofReal_le_ofReal hC)
  tt P a b A a' b' h1 h2 := (h.5 P a b A a' b' h1 h2).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)
  dt P a b A a' b' h1 h2 := (h.6 P a b A a' b' h1 h2).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)
  td P a b A a' b' h1 h2 := (h.7 P a b A a' b' h1 h2).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

end AlmostSureLFPP.Pfb
