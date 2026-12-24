import AlmostSureLFPP.EvfGeo
import AlmostSureLFPP.LczReg

/-!
# Step B1 (noise model), part 1: comparison of the internal metrics of a set

`Cmp V L F G`: every `F`-curve of finite length in `V` is a `G`-curve of finite length, at most `L` times as long. Then the internal distances of the subsets of `V` are compared in the same way (`Cmp.set`).
Equal internal metrics stay equal after multiplication by one weight (`ag_W`), and a weight between `e^{-ψη}` and `e^{ψη}` on `V` gives `Cmp V e^{ψη}` in both directions (`cmp_W`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Evn
open Skel Evf
variable {d : ℕ}

/-- finite `F`-curves in `V` are finite `G`-curves, at most `L` times as long -/
def Cmp (V : Set (Space d)) (L : ℝ) (F G : ExtMetric (Space d)) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F V P a b → FinCurve G V P a b ∧ G.len P a b ≤ ENNReal.ofReal L * F.len P a b

variable {V S : Set (Space d)} {E F G F' G' : ExtMetric (Space d)} {P : ℝ → Space d} {a b L L' : ℝ}

theorem cmp_ag (h : Ag V F G) : Cmp V 1 F G := fun P a b hP => ⟨h.finCurve Subset.rfl hP, by rw [ENNReal.ofReal_one, one_mul, h.len_eq Subset.rfl hP]⟩

theorem Cmp.trans (hL' : 0 ≤ L') (h : Cmp V L E F) (h' : Cmp V L' F G) : Cmp V (L' * L) E G := fun P a b hP => by
  obtain ⟨h1, h2⟩ := h P a b hP
  obtain ⟨h3, h4⟩ := h' P a b h1
  refine ⟨h3, h4.trans ?_⟩
  rw [ENNReal.ofReal_mul hL', mul_assoc]
  exact mul_le_mul_right h2 _

theorem Cmp.mono (h : Cmp V L F G) (hL : L ≤ L') : Cmp V L' F G := fun P a b hP =>
  ⟨(h P a b hP).1, (h P a b hP).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hL) _)⟩

theorem Cmp.sub (h : Cmp V L F G) (hS : S ⊆ V) (hP : FinCurve F S P a b) : FinCurve G S P a b ∧ G.len P a b ≤ ENNReal.ofReal L * F.len P a b :=
  have h1 := h P a b ⟨hP.1, hP.2, hP.3.mono_right hS⟩
  ⟨⟨h1.1.1, h1.1.2, hP.3⟩, h1.2⟩

theorem Cmp.isArm {z : Space d} {r : ℝ} (h : Cmp V L F G) (hS : shl z r ⊆ V) (hP : IsArm F z r P a b) : IsArm G z r P a b := ⟨(h.sub hS hP.1).1, hP.2, hP.3⟩

theorem Cmp.dist (hL : 0 < L) (h : Cmp V L F G) (hS : S ⊆ V) (x y : Space d) : NonposCharge.intDist G S x y ≤ ENNReal.ofReal L * NonposCharge.intDist F S x y := by
  have h0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have h1 : (ENNReal.ofReal L)⁻¹ * NonposCharge.intDist G S x y ≤ NonposCharge.intDist F S x y := by
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨P, l, hP, rfl, rfl, hl⟩ := exists_finCurve hc
    obtain ⟨h2, h3⟩ := h.sub hS hP
    refine (mul_le_mul_right ((Proofs.intDist_le_len h2.1 h2.3).trans h3) _).trans_lt ?_
    rwa [ENNReal.inv_mul_cancel_left h0 ENNReal.ofReal_ne_top]
  calc _ = ENNReal.ofReal L * ((ENNReal.ofReal L)⁻¹ * NonposCharge.intDist G S x y) := (ENNReal.mul_inv_cancel_left h0 ENNReal.ofReal_ne_top).symm
    _ ≤ _ := mul_le_mul_right h1 _

theorem Cmp.set (hL : 0 < L) (h : Cmp V L F G) (hS : S ⊆ V) (A B : Set (Space d)) : intSetDist G S A B ≤ ENNReal.ofReal L * intSetDist F S A B := by
  have h0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  simp only [intSetDist, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => h.dist hL hS x y

/-! ### Weights -/

/-- **Equal internal metrics stay equal under a common weight.** -/
theorem cmp_W_congr {ψ : ℝ} (hF : IsLocallyRegular F) (hG : IsLocallyRegular G) (h : Ag V F G) (g : C(Space d, ℝ)) : Cmp V 1 (Lcz.W ψ F g) (Lcz.W ψ G g) := fun P a b hP => by
  have h1 := (Lcz.W_curve hF g P a b).1 ⟨hP.1, hP.2⟩
  have hc : FinCurve F V P a b := ⟨h1.1, h1.2, hP.3⟩
  have h2 := h.finCurve Subset.rfl hc
  have h3 := (Lcz.W_curve (ψ := ψ) hG g P a b).2 ⟨h2.1, h2.2⟩
  refine ⟨⟨h3.1, h3.2, hP.3⟩, ?_⟩
  rw [ENNReal.ofReal_one, one_mul, Lcz.W, Lcz.W, weylMet_len_eq hF (continuous_expW ψ g) (expW_pos ψ g) hc.1, weylMet_len_eq hG (continuous_expW ψ g) (expW_pos ψ g) h2.1]
  refine HigherDimLQGMetric.partitionSup_mono fun u v hu huv hv => mul_le_mul' le_rfl ?_
  have hs := Icc_subset_Icc hu hv
  exact (h.len_eq Subset.rfl (P := P) (a := u) (b := v) ⟨⟨huv, hc.1.2.mono hs⟩, ne_top_of_le_ne_top hc.2 (eVariationOn.mono _ hs), hc.3.mono_left hs⟩).le

/-- a change of the weight by a factor `≤ e^{ψη}` on `V` -/
theorem cmp_W {ψ η : ℝ} (hψ : 0 < ψ) (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) (hη : ∀ x ∈ V, g' x - g x ≤ η) : Cmp V (Real.exp (ψ * η)) (Lcz.W ψ E g) (Lcz.W ψ E g') := fun _ _ _ hP =>
  Lcz.len_change hψ hE g g' hP hη

/-- the same for path metrics of fields which differ by at most `η` on `V` -/
theorem cmp_pathMet {ψ η : ℝ} (hψ : 0 < ψ) (φ φ' : C(Space d, ℝ)) (hη : ∀ x ∈ V, φ' x - φ x ≤ η) : Cmp V (Real.exp (ψ * η)) (pathMet ψ φ) (pathMet ψ φ') := by
  have h1 : pathMet ψ φ = Lcz.W ψ (pathMet ψ φ) 0 := (Lcz.W_zero (pathMet_isLocallyRegular ψ φ)).symm
  have h2 : pathMet ψ φ' = Lcz.W ψ (pathMet ψ φ) (φ' - φ) := by rw [← Lcz.pathMet_W, add_sub_cancel]
  rw [h2]; nth_rw 1 [h1]
  exact cmp_W hψ (pathMet_isLocallyRegular ψ φ) _ _ fun x hx => by simpa using hη x hx

end AlmostSureLFPP.Evn
