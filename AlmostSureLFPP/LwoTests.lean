import AlmostSureLFPP.LwoJoin
import AlmostSureLFPP.LwoMatch

/-!
# Step C10b, part 5: every test is coded

`cod_on`: for every test `t` and depth `v` the pairs of metrics for which `t.On v` fails are an analytic set. For junctions the centres and radii are rational, so the quantifier "there are `N` shells" is countable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Lwo
variable {d : ℕ}

theorem cod_mixed (z : Space d) (r κ C ρ : ℝ) : Cod fun F G : ExtMetric (Space d) => MixedContact F G κ z r C ρ := by
  refine (cod_join z r (isOpen_buf z r) 0 (ENNReal.ofReal C) (ENNReal.ofReal C * ENNReal.ofReal κ) ρ).congr fun M N => ?_
  simp only [Join, MixedContact, zero_add, mul_add, mul_assoc]

theorem cod_contact (z : Space d) (r C : ℝ) : Cod fun F _ : ExtMetric (Space d) => Contact F z r C := by
  refine (cod_join z r (isOpen_buf z r) 0 (ENNReal.ofReal C) (ENNReal.ofReal C) 0).fst.congr fun M _ => ?_
  simp only [Join, Contact, zero_add, mul_add, Jon.nb_zero]
  exact ⟨fun h P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ => h _ _ _ _ _ _ h₂ h₁, fun h P a b A a' b' h₁ h₂ => h _ _ _ _ _ _ h₂ h₁⟩

theorem countable_solidCtr : (solidCtr d).Countable := by
  refine (countable_range fun k : Fin d → ℤ => (WithLp.toLp 2 fun i => (k i : ℝ) / 16 : Space d)).mono ?_
  rintro w ⟨⟨k, hk⟩, -⟩
  exact ⟨k, by ext i; exact (hk i).symm⟩

theorem cod_half (Λ : ℝ) : Cod fun F _ : ExtMetric (Space d) => Half F Λ := by
  have : Countable (solidCtr d) := countable_solidCtr
  have hm := measurable_intSetDist (isCompact_shl (0 : Space d) 1) (isCompact_lsph 0 1) (isCompact_lsph 0 2)
  have h1 : Cod fun F _ : ExtMetric (Space d) => ENNReal.ofReal Λ⁻¹ ≤ intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) := .of_meas (measurableSet_le measurable_const hm) fun _ _ => Iff.rfl
  have h2 : Cod fun F _ : ExtMetric (Space d) => intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal Λ := .of_meas (measurableSet_le hm measurable_const) fun _ _ => Iff.rfl
  have h3 : Cod fun F _ : ExtMetric (Space d) => ∀ w : solidCtr d × solidCtr d, intSetDist F (buf 0 1) (cbox w.1 (1 / 16)) (cbox w.2 (1 / 16)) ≤ ENNReal.ofReal Λ :=
    .all fun w => cod_dist (isOpen_buf 0 1) (isCompact_cbox _ _) (isCompact_cbox _ _) _
  exact ((h1.and h2).and (h3.and (cod_contact 0 1 Λ))).congr fun M _ =>
    ⟨fun h => ⟨h.1.1, h.1.2, fun w hw w' hw' => h.2.1 (⟨w, hw⟩, ⟨w', hw'⟩), h.2.2⟩, fun h => ⟨⟨h.1, h.2⟩, fun w => h.3 _ w.1.2 _ w.2.2, h.4⟩⟩

theorem cod_pkg (Λ ρ : ℝ) : Cod fun F G : ExtMetric (Space d) => PkgEv F G Λ ρ :=
  (((cod_half Λ).and (cod_half Λ).swap).and ((cod_mixed 0 1 1 Λ ρ).and (cod_mixed 0 1 1 Λ ρ).swap)).congr fun _ _ =>
    ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.3, h.4⟩⟩

theorem cod_tau1 (H τ s ρ : ℝ) : Cod fun F G : ExtMetric (Space d) => Tau F G H τ s ρ := cod_join 0 1 (isOpen_buf 0 1) _ _ _ ρ

theorem cod_start1 (H ρ : ℝ) : Cod fun F G : ExtMetric (Space d) => Start F G H ρ := cod_start isOpen_bufS (isCompact_cbox _ _) _ _ ρ

theorem cod_tau (H τ ρ : ℝ) : Cod fun F G : ExtMetric (Space d) => TauEv F G H τ ρ :=
  ((((cod_tau1 H τ τ 0).fst.and (cod_tau1 H τ τ 0).snd).and ((cod_tau1 H τ H ρ).and (cod_tau1 H τ H ρ).swap)).and ((cod_start1 H ρ).and (cod_start1 H ρ).swap)).congr fun _ _ =>
    ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩, fun h => ⟨⟨⟨h.1, h.2⟩, h.3, h.4⟩, h.5, h.6⟩⟩

theorem cod_root (H τ : ℝ) : Cod fun F _ : ExtMetric (Space d) => RootOK F H τ := by
  refine ((cod_len 0 1 (ENNReal.ofReal H⁻¹)).and (cod_join 0 32 (isOpen_buf 0 32) (ENNReal.ofReal H) (ENNReal.ofReal τ) (ENNReal.ofReal τ) 0).fst).congr fun M _ => ?_
  simp only [Join, RootOK, mul_add, Jon.nb_zero, add_assoc]

/-! ### Junctions -/

/-- `N` rational centres and radii -/
abbrev Rt (d N : ℕ) : Type := Fin N → (Fin d → ℚ) × ℚ

def ctr {N : ℕ} (s : Rt d N) (i : Fin N) : Space d := WithLp.toLp 2 fun k => ((s i).1 k : ℝ)
def rds {N : ℕ} (s : Rt d N) (i : Fin N) : ℝ := (s i).2

/-- the conditions on the shells which do not speak about the metric -/
def Pos {N : ℕ} (η : ℝ) (s : Rt d N) (x : Space d) : Prop :=
  (∀ i, 3 * η ≤ rds s i ∧ x ∈ cbox (ctr s i) (rds s i / 10) ∧ buf (ctr s i) (rds s i) ⊆ cbox x (1 / 40)) ∧ Pairwise fun i k => Disjoint (buf (ctr s i) (rds s i)) (buf (ctr s k) (rds s k))

theorem isClosed_Pos {N : ℕ} (η : ℝ) (s : Rt d N) : IsClosed {x | Pos η s x} := by
  have h1 : ∀ i, IsClosed {x : Space d | buf (ctr s i) (rds s i) ⊆ cbox x (1 / 40)} := fun i => by
    have : {x : Space d | buf (ctr s i) (rds s i) ⊆ cbox x (1 / 40)} = ⋂ y ∈ buf (ctr s i) (rds s i), cbox y (1 / 40) := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h y hy k => by rw [abs_sub_comm]; exact h hy k, fun h y hy k => by rw [abs_sub_comm]; exact h y hy k⟩
    rw [this]; exact isClosed_biInter fun y _ => (isCompact_cbox _ _).isClosed
  simp only [Pos, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_const.inter ((isCompact_cbox (ctr s i) (rds s i / 10)).isClosed.inter (h1 i))).inter isClosed_const

theorem junc_iff {F : ExtMetric (Space d)} {η C : ℝ} {N : ℕ} : JuncOK F η C N ↔ ∀ x ∈ shl (0 : Space d) 1, ∃ s : Rt d N, Pos η s x ∧ ∀ i, Contact F (ctr s i) (rds s i) C := by
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨w, ρ, h1, h2, h3⟩
    choose w' hw using fun i => (h3 i).1
    choose ρ' hρ using fun i => (h3 i).2
    have e1 : ctr (fun i => (w' i, ρ' i)) = w := funext fun i => by ext k; exact (hw i k).symm
    have e2 : rds (fun i => (w' i, ρ' i)) = ρ := funext fun i => (hρ i).symm
    refine ⟨fun i => (w' i, ρ' i), ⟨?_, ?_⟩, ?_⟩ <;> simp only [e1, e2]
    · exact fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.1⟩
    · exact h2
    · exact fun i => (h1 i).2.2.2
  · rintro ⟨s, ⟨h1, h2⟩, h3⟩
    exact ⟨ctr s, rds s, fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, h3 i⟩, h2, fun i => ⟨fun k => ⟨_, rfl⟩, _, rfl⟩⟩

theorem cod_junc (η C : ℝ) (N : ℕ) : Cod fun F _ : ExtMetric (Space d) => JuncOK F η C N := by
  choose S hS e using fun (s : Rt d N) (i : Fin N) => cod_contact (ctr s i) (rds s i) C
  have hT : An ((univ ×ˢ shl (0 : Space d) 1 : Set ((Sp d × Sp d) × Space d)) ∩ ⋂ s : Rt d N, ((Prod.snd ⁻¹' {x | Pos η s x}ᶜ) ∪ ⋃ i, Prod.fst ⁻¹' S s i)) :=
    (An.of_meas (MeasurableSet.univ.prod (isCompact_shl 0 1).isClosed.measurableSet)).inter (.iInter fun s => (An.of_meas ((isClosed_Pos η s).measurableSet.compl.preimage measurable_snd)).union (.iUnion fun i => (hS s i).preimage measurable_fst))
  refine ⟨_, hT.proj, fun M N hM hN => ?_⟩
  refine Iff.trans ?_ (not_congr junc_iff.symm)
  have e' : ∀ s i, (M, N) ∈ S s i ↔ ¬ Contact M.toExtMetric (ctr s i) (rds s i) C := fun s i => e s i M N hM hN
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_iInter, mem_union, mem_preimage, mem_compl_iff, mem_iUnion, e', not_forall, not_exists, not_and, exists_prop]
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun s => ?_
  tauto

/-! ### All tests -/

theorem cod_on (t : Tst) (v : ℝ) : Cod (t.On (d := d) v) := by
  induction t with
  | pkg Λ => exact cod_pkg Λ _
  | tau H τ => exact cod_tau H τ _
  | root H τ => exact (cod_root H τ).and (cod_root H τ).swap
  | junc η C N => exact (cod_junc η C N).and (cod_junc η C N).swap
  | lm cap η ζ => exact (cod_lm cap η ζ).and (cod_lm cap η ζ).swap
  | and t t' h h' => exact h.and h'

end AlmostSureLFPP.Lwo
