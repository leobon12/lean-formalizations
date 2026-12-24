import AlmostSureLFPP.SkelVocC

/-!
# Step B1 (field model), part 1: a test depends only on the internal metrics of the shell `{3/16 < |x| < 79}`

`Ag V F G`: the internal metrics of `F` and `G` on `V` are the same. Then the curves of finite length in `V`, their lengths, and the internal distances of all subsets of `V` are the same (`finCurve`, `len_eq`, `intDist_sub`). So every test on `A_1(0)` which holds for `(D,T)` holds for `(D',T')` (`on_congr`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace AlmostSureLFPP.Evf
open Skel
variable {d : ℕ}

/-- the internal metrics on `V` agree -/
def Ag (V : Set (Space d)) (F G : ExtMetric (Space d)) : Prop := ∀ x y, NonposCharge.intDist F V x y = NonposCharge.intDist G V x y

variable {V S : Set (Space d)} {F G F' G' : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}

theorem Ag.symm (h : Ag V F G) : Ag V G F := fun x y => (h x y).symm
theorem Ag.trans {E : ExtMetric (Space d)} (h : Ag V F G) (h' : Ag V G E) : Ag V F E := fun x y => (h x y).trans (h' x y)

theorem le_intDist (F : ExtMetric (Space d)) (V : Set (Space d)) (x y : Space d) : F (x, y) ≤ NonposCharge.intDist F V x y := edist_le_internalEDist (F.pt '' V) (F.pt x) (F.pt y)

theorem mem_of_lt_top {x y : Space d} (h : NonposCharge.intDist F V x y < ∞) : x ∈ V ∧ y ∈ V := by
  obtain ⟨l, Q, hl, hQ, h0, h1, -⟩ := exists_unit_path h
  exact ⟨h0 ▸ hQ (left_mem_Icc.2 hl), h1 ▸ hQ (right_mem_Icc.2 hl)⟩

/-- it is enough to know the distances of the points of `V` -/
theorem ag_of_mem (h : ∀ x ∈ V, ∀ y ∈ V, NonposCharge.intDist F V x y = NonposCharge.intDist G V x y) : Ag V F G := fun x y => by
  by_cases h' : x ∈ V ∧ y ∈ V
  · exact h x h'.1 y h'.2
  · rw [not_lt_top_iff.1 fun h1 => h' (mem_of_lt_top h1), not_lt_top_iff.1 fun h1 => h' (mem_of_lt_top h1)]

/-- a curve of finite length in `V` for `F` is one for `G`, and it is not longer -/
theorem Ag.curve (h : Ag V F G) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) (hV : MapsTo P (Icc a b) V) : G.IsCurve P a b ∧ G.len P a b ≤ F.len P a b := by
  constructor
  · refine ⟨hP.1, continuousOn_iff_continuous_domRestrict.2 ?_⟩
    have h1 := S17.continuous_into_internal_of_finite_len F hP.1 hP.2 hL V hV
    have hi : LipschitzWith 1 fun z : (F.internalMetric V).Space => G.pt ((F.internalMetric V).val z : Space d) := fun z w => by
      rw [ENNReal.coe_one, one_mul]
      exact (le_intDist G V _ _).trans (h _ _).symm.le
    exact hi.continuous.comp h1
  · refine iSup_le fun p => ?_
    have hm := p.2.2.1
    have hI := p.2.2.2
    refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i ∈ Finset.range p.1, F.len P (p.2.1 i) (p.2.1 (i + 1))).trans ?_
    · change G (P (p.2.1 (i + 1)), P (p.2.1 i)) ≤ _
      rw [G.comm]
      refine (le_intDist G V _ _).trans ((h _ _).symm.le.trans ?_)
      have hs := Icc_subset_Icc (hI i).1 (hI (i + 1)).2
      exact Proofs.intDist_le_len ⟨hm (Nat.le_succ i), hP.2.mono hs⟩ (hV.mono_left hs)
    · have h1 : ∀ n, ∑ i ∈ Finset.range n, F.len P (p.2.1 i) (p.2.1 (i + 1)) = F.len P (p.2.1 0) (p.2.1 n) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, F.len_add P (hm (Nat.zero_le n)) (hm (Nat.le_succ n))]
      rw [h1]
      exact eVariationOn.mono _ (Icc_subset_Icc (hI 0).1 (hI _).2)

theorem Ag.finCurve (h : Ag V F G) (hS : S ⊆ V) (hP : FinCurve F S P a b) : FinCurve G S P a b :=
  have h1 := h.curve hP.curve hP.finite (hP.mapsTo.mono_right hS)
  ⟨h1.1, ne_top_of_le_ne_top hP.finite h1.2, hP.mapsTo⟩

theorem Ag.len_eq (h : Ag V F G) (hS : S ⊆ V) (hP : FinCurve F S P a b) : G.len P a b = F.len P a b :=
  have hG := h.finCurve hS hP
  le_antisymm (h.curve hP.curve hP.finite (hP.mapsTo.mono_right hS)).2 (h.symm.curve hG.curve hG.finite (hG.mapsTo.mono_right hS)).2

/-- a curve of finite length below any bound of the internal distance -/
theorem exists_finCurve {x y : Space d} {c : ℝ≥0∞} (h : NonposCharge.intDist F S x y < c) : ∃ (P : ℝ → Space d) (l : ℝ), FinCurve F S P 0 l ∧ P 0 = x ∧ P l = y ∧ F.len P 0 l < c := by
  obtain ⟨l, P, hl, hPS, h0, h1, hc, hlip⟩ := exists_unit_path h
  have hle : F.len P 0 l ≤ ENNReal.ofReal l := by
    have h1 := (lip_iff.2 hlip).comp_eVariationOn_le (mapsTo_id (Icc 0 l))
    rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul, sub_zero] at h1
    exact h1
  exact ⟨P, l, ⟨⟨hl, (lip_iff.2 hlip).continuousOn⟩, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, hPS⟩, h0, h1, hle.trans_lt hc⟩

theorem Ag.le_sub (h : Ag V F G) (hS : S ⊆ V) (x y : Space d) : NonposCharge.intDist G S x y ≤ NonposCharge.intDist F S x y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨P, l, hP, rfl, rfl, hl⟩ := exists_finCurve hc
  have h1 := h.finCurve hS hP
  exact (Proofs.intDist_le_len h1.curve h1.mapsTo).trans_lt ((h.len_eq hS hP).le.trans_lt hl)

/-- the internal metrics of all subsets agree -/
theorem Ag.mono (h : Ag V F G) (hS : S ⊆ V) : Ag S F G := fun x y => le_antisymm (h.symm.le_sub hS x y) (h.le_sub hS x y)

theorem Ag.set (h : Ag V F G) (hS : S ⊆ V) (A B : Set (Space d)) : intSetDist F S A B = intSetDist G S A B := by
  simp only [intSetDist, h.mono hS _ _]

theorem Ag.isArm {z : Space d} {r : ℝ} (h : Ag V F G) (hS : shl z r ⊆ V) (hP : IsArm F z r P a b) : IsArm G z r P a b := ⟨h.finCurve hS hP.1, hP.2, hP.3⟩

theorem Ag.contact {z : Space d} {r C : ℝ} (h : Ag V F G) (hr : 0 < r) (hV : buf z r ⊆ V) (H : Contact F z r C) : Contact G z r C := fun P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ => by
  have hs := (shl_subset_buf z hr).trans hV
  have h1 := h.symm.isArm hs h₁
  have h2 := h.symm.isArm hs h₂
  rw [← h.set hV, h.len_eq hs h1.1, h.len_eq hs h2.1]
  exact H _ _ _ _ _ _ h1 h2

/-! ### The tests -/

/-- the shell on which the tests live -/
def shell (d : ℕ) : Set (Space d) := obox 0 79 \ cbox 0 (3 / 16)

theorem annulus_sub {s t : ℝ} (hs : 3 / 16 ≤ s) (ht : t ≤ 79) : obox (0 : Space d) t \ cbox 0 s ⊆ shell d := fun _ hx => ⟨fun i => (hx.1 i).trans_le ht, fun h => hx.2 fun i => (h i).trans hs⟩

theorem buf_one : buf (0 : Space d) 1 ⊆ shell d := annulus_sub (by norm_num) (by norm_num)
theorem buf_32 : buf (0 : Space d) 32 ⊆ shell d := annulus_sub (by norm_num) (by norm_num)
theorem bufS_sub : bufS d ⊆ shell d := annulus_sub (by norm_num) (by norm_num)
theorem shl_one : shl (0 : Space d) 1 ⊆ shell d := (shl_subset_buf _ one_pos).trans buf_one
theorem shl_32 : shl (0 : Space d) 32 ⊆ shell d := (shl_subset_buf _ (by norm_num)).trans buf_32

theorem near_sub {x : Space d} (hx : x ∈ shl 0 1) : cbox x (1 / 40) ⊆ shell d := fun y hy => by
  refine ⟨fun i => ?_, fun h => hx.2 fun i => ?_⟩
  · have h1 := hx.1 i
    have h2 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h2
    linarith [hy i]
  · have h2 := abs_add_le (x i - y i) (y i - (0 : Space d) i)
    rw [sub_add_sub_cancel, abs_sub_comm (x i) (y i)] at h2
    linarith [hy i, h i]

variable {C κ ρ H τ σ η cap ζ v : ℝ}

theorem half_congr (h : Ag (shell d) F F') (H : Half F C) : Half F' C :=
  ⟨h.set shl_one _ _ ▸ H.1, h.set shl_one _ _ ▸ H.2, fun w hw w' hw' => h.set buf_one _ _ ▸ H.3 w hw w' hw', h.contact one_pos buf_one H.4⟩

theorem mixed_congr (h : Ag (shell d) F F') (h' : Ag (shell d) G G') (H : MixedContact F G κ 0 1 C ρ) : MixedContact F' G' κ 0 1 C ρ := fun P a b A a' b' h₁ h₂ => by
  have h1 := h.symm.isArm shl_one h₁
  have h2 := h'.symm.isArm shl_one h₂
  rw [← h'.set buf_one, h.len_eq shl_one h1.1, h'.len_eq shl_one h2.1]
  exact H _ _ _ _ _ _ h1 h2

theorem tau_congr (h : Ag (shell d) F F') (h' : Ag (shell d) G G') (K : Tau F G H τ σ ρ) : Tau F' G' H τ σ ρ := fun P a b A a' b' h₁ h₂ => by
  have h1 := h.symm.isArm shl_one h₁
  have h2 := h'.symm.isArm shl_one h₂
  rw [← h'.set buf_one, h.len_eq shl_one h1.1, h'.len_eq shl_one h2.1]
  exact K _ _ _ _ _ _ h1 h2

theorem start_congr (h : Ag (shell d) F F') (h' : Ag (shell d) G G') (K : Start F G H ρ) : Start F' G' H ρ := fun P a b h₁ => by
  have h1 := h.symm.isArm shl_one h₁
  rw [← h'.set bufS_sub, h.len_eq shl_one h1.1]
  exact K _ _ _ h1

theorem root_congr (h : Ag (shell d) F F') (K : RootOK F H τ) : RootOK F' H τ := by
  refine ⟨fun P a b h₁ => ?_, fun P a b A a' b' h₁ h₂ => ?_⟩
  · have h1 := h.symm.isArm shl_one h₁
    rw [h.len_eq shl_one h1.1]; exact K.1 _ _ _ h1
  · have h1 := h.symm.isArm shl_32 h₁
    have h2 := h.symm.isArm shl_32 h₂
    rw [← h.set buf_32, h.len_eq shl_32 h1.1, h.len_eq shl_32 h2.1]
    exact K.2 _ _ _ _ _ _ h1 h2

theorem junc_congr {N : ℕ} (hη : 0 < η) (h : Ag (shell d) F F') (K : JuncOK F η C N) : JuncOK F' η C N := fun x hx => by
  obtain ⟨w, ρ, h1, h2⟩ := K x hx
  exact ⟨w, ρ, fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.1, h.contact (by linarith [(h1 i).1]) ((h1 i).2.2.1.trans (near_sub hx)) (h1 i).2.2.2⟩, h2⟩

theorem lm_congr {s t : ℝ} (h : Ag (shell d) F F') (h' : Ag (shell d) G G') (K : LocalMatch F G s t 0 1 cap η ζ) : LocalMatch F' G' s t 0 1 cap η ζ := fun P a b h₁ hl => by
  have h1 := h.symm.isArm shl_one h₁
  rw [h.len_eq shl_one h1.1] at hl ⊢
  obtain ⟨P', a', b', h2, h3, h4, h5⟩ := K _ _ _ h1 hl
  exact ⟨P', a', b', h'.finCurve buf_one h2, h3, h4, (h'.len_eq buf_one h2).le.trans h5⟩

/-- **A test on `A_1(0)` depends only on the internal metrics of `{3/16 < |x| < 79}`.** -/
theorem on_congr : ∀ {t : Tst}, t.Ok → ∀ {v : ℝ} {D D' T T' : ExtMetric (Space d)}, Ag (shell d) D D' → Ag (shell d) T T' → t.On v D T → t.On v D' T'
  | .pkg _, _, _, _, _, _, _, h, h', K => ⟨half_congr h K.1, half_congr h' K.2, mixed_congr h h' K.3, mixed_congr h' h K.4⟩
  | .tau _ _, _, _, _, _, _, _, h, h', K => ⟨tau_congr h h K.1, tau_congr h' h' K.2, tau_congr h h' K.3, tau_congr h' h K.4, start_congr h h' K.5, start_congr h' h K.6⟩
  | .root _ _, _, _, _, _, _, _, h, h', K => ⟨root_congr h K.1, root_congr h' K.2⟩
  | .junc _ _ _, ho, _, _, _, _, _, h, h', K => ⟨junc_congr ho.1 h K.1, junc_congr ho.1 h' K.2⟩
  | .lm _ _ _, _, _, _, _, _, _, h, h', K => ⟨lm_congr h h' K.1, lm_congr h' h K.2⟩
  | .and _ _, ho, _, _, _, _, _, h, h', K => ⟨on_congr ho.1 h h' K.1, on_congr ho.2 h h' K.2⟩

end AlmostSureLFPP.Evf
