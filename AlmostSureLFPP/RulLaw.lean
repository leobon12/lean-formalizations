import AlmostSureLFPP.RulLsc
import AlmostSureLFPP.DirCrit
import AlmostSureLFPP.NzrMetric
import StrongConfluence.LfpWeyl
import StrongConfluence.LfpMeas
import StrongConfluence.LfpAlg

/-!
# Step C12, fourth part: what is known for one field `h` holds for the law of the field

The hypothesis of C12 speaks about one probability space. `lim_law`: if almost surely `e^{ψ f_i}T_n → e^{ψ f_i}·E(h)` for the directions `f_i` and for `0`, and `E(h)` is a length metric, comparable to `D(h)`, then the same is true for almost every `g` for the law of `h`.
The set of `g` where this holds is null-measurable: "the limit is an lsc length metric" is a coanalytic condition (`StrongConfluence.Lfp`); that the limit is `e^{ψ f_i}·E(g)` is then automatic (`weyl_of_limits`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge
open StrongConfluence (lfppEpi lfpp)
open StrongConfluence.Lfp
open scoped ENNReal StrongConfluence.Lfp

namespace AlmostSureLFPP.Rul
open Skel
variable {d : ℕ}

/-- the two forms of the path metric as an lsc function -/
theorem lfppEpi_one (ψ : ℝ) (φ : C(Space d, ℝ)) : lfppEpi ψ 1 φ = pLSC ψ φ := by
  refine Subtype.ext (funext fun p => ?_)
  have h1 : lfppEpi ψ 1 φ p = pLSC ψ φ p := by
    rw [lfppEpi_apply, inv_one, ENNReal.ofReal_one, one_mul, pLSC_apply]
    exact lfpp_eq_lib ψ φ p.1 p.2
  exact h1

variable {S : Type*} [MeasurableSpace S] {ψ : ℝ}

/-- **the limit is an lsc length metric**: transfer to the law -/
theorem exists_length_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → S} (hh : Measurable h) {φ : ℕ → S → C(Space d, ℝ)} (hφ : ∀ n, Measurable (φ n))
    (H : ∀ᵐ ω ∂P, ∃ M : LSCMetric (Space d), M.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n (h ω))) atTop (𝓝 M.toEpigraph)) :
    ∀ᵐ s ∂(P.map h), ∃ M : LSCMetric (Space d), M.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n s)) atTop (𝓝 M.toEpigraph) := by
  classical
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
  have : Nonempty (Epi d) := ⟨lfppEpi 0 1 0⟩
  let F : ℕ → S → Epi d := fun n s => lfppEpi ψ 1 (φ n s)
  have hF : ∀ n, Measurable (F n) := fun n => (measurable_lfppEpi ψ 1).comp (hφ n)
  have hc : MeasurableSet {s | ∃ e, Tendsto (fun n => F n s) atTop (𝓝 e)} := measurableSet_exists_tendsto hF
  have hl : Measurable fun s => limUnder atTop fun n => F n s := measurable_limUnder hF
  -- existence of the limit
  have h1 : ∀ᵐ s ∂(P.map h), (∃ e, Tendsto (fun n => F n s) atTop (𝓝 e)) ∧ (limUnder atTop fun n => F n s) ∈ range (LSCMetric.toEpigraph (α := Space d)) := by
    refine ae_map_of_nullMeasurable hh.aemeasurable (hc.nullMeasurableSet.inter ?_) (H.mono fun ω ⟨M, _, hM⟩ => ⟨⟨_, hM⟩, ?_⟩)
    · exact (nullMeasurableSet_range ((P.map h).map fun s => limUnder atTop fun n => F n s)).preimage ⟨hl, Measure.AbsolutelyContinuous.rfl⟩
    · rw [show (limUnder atTop fun n => F n (h ω)) = M.toEpigraph from Tendsto.limUnder_eq hM]; exact ⟨M, rfl⟩
  have h2 : ∀ᵐ s ∂(P.map h), ∃ M : LSCMetric (Space d), Tendsto (fun n => F n s) atTop (𝓝 M.toEpigraph) := by
    filter_upwards [h1] with s ⟨⟨e, he⟩, M, hM⟩
    refine ⟨M, ?_⟩
    rw [hM, show (limUnder atTop fun n => F n s) = e from Tendsto.limUnder_eq he]; exact he
  -- the limit as a function
  let M : S → LSCMetric (Space d) := fun s => if hs : ∃ M : LSCMetric (Space d), Tendsto (fun n => F n s) atTop (𝓝 M.toEpigraph) then hs.choose else S12.infiniteDiscreteMetric (Space d)
  have hM : ∀ s, (∃ M : LSCMetric (Space d), Tendsto (fun n => F n s) atTop (𝓝 M.toEpigraph)) → Tendsto (fun n => F n s) atTop (𝓝 (M s).toEpigraph) := fun s hs => by
    simp only [M, hs, dite_true]; exact hs.choose_spec
  have h3 : AEMeasurable M (P.map h) := aemeasurable_of_toEpi (hl.aemeasurable.congr (h2.mono fun s hs => Tendsto.limUnder_eq (hM s hs)))
  have h4 : ∀ᵐ s ∂(P.map h), ¬ BadLen (M s) := by
    refine ae_map_of_metric hh h3 (p := fun D => ¬ BadLen D) (fun μ _ => (nullMeasurableSet_badLen μ).compl) (H.mono fun ω ⟨M', hM', hlim⟩ => ?_)
    have e : M (h ω) = M' := LSCMetric.toEpigraph_injective (tendsto_nhds_unique (hM _ ⟨M', hlim⟩) hlim)
    rw [e]; exact (isLength_iff (barrier hlim)).1 hM'
  filter_upwards [h2, h4] with s h5 h6
  exact ⟨M s, (isLength_iff (barrier (hM s h5))).2 h6, hM s h5⟩

/-- comparability is a countable condition on distances of balls -/
theorem le_iff_setDist {c : ℝ≥0∞} (h0 : c ≠ 0) (hc : c ≠ ∞) {F G : Space d × Space d → ℝ≥0∞} (hF : LowerSemicontinuous F) :
    (∀ p, F p ≤ c * G p) ↔ ∀ i j n : ℕ, setDist F (Dir.bl d 1 i n) (Dir.bl d 1 j n) ≤ c * setDist G (Dir.bl d 1 i n) (Dir.bl d 1 j n) := by
  constructor
  · intro h i j n
    simp only [setDist, ENNReal.mul_iInf_of_ne h0 hc]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => h (x, y)
  · rintro h ⟨x, y⟩
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨r, hr, h1⟩ := Dir.exists_ball_gt hF ht
    obtain ⟨N, hN⟩ := Dir.exists_small hr
    obtain ⟨i, hi⟩ := Dir.exists_bl x N
    obtain ⟨j, hj⟩ := Dir.exists_bl y N
    have h2 : t ≤ setDist F (Dir.bl d 1 i N) (Dir.bl d 1 j N) := by
      rw [setDist_eq_iInf_prod]
      exact le_iInf₂ fun p hp => (h1 p.1 p.2 ((Dir.bl_near hi (Dir.bl_mono i N hp.1)).trans (hN N le_rfl)) ((Dir.bl_near hj (Dir.bl_mono j N hp.2)).trans (hN N le_rfl))).le
    exact h2.trans ((h i j N).trans (mul_le_mul' le_rfl (Dir.setDist_le_apply G (Dir.mem_bl hi) (Dir.mem_bl hj))))

/-- what is needed of the field: `E` is comparable to `D` and is the limit of the approximations, for all directions -/
structure Set1 (ψ K : ℝ) (dir : ℕ → C(Space d, ℝ)) (D E : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)) : Prop where
  cmp : Cmp K D.toExtMetric E.toExtMetric
  lim : Lim ψ 1 dir E φ

variable {dir : ℕ → C(Space d, ℝ)}

/-- from convergence of all weighted metrics to length metrics back to the setting of J19 -/
theorem lim_of_limits (hψ : 0 < ψ) (hdir : IsDir dir) {E : LSCMetric (Space d)} (hE : E.toExtMetric.IsLength) {φ : ℕ → C(Space d, ℝ)} (h0 : Tendsto (fun n => lfppEpi ψ 1 (φ n)) atTop (𝓝 E.toEpigraph))
    (h : ∀ i, ∃ M : LSCMetric (Space d), M.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n + dir i)) atTop (𝓝 M.toEpigraph)) : Lim ψ 1 dir E φ := by
  choose M hM hlim using h
  refine ⟨hψ, le_rfl, hdir, hE, fun P a b hP _ => (barrier h0).continuousOn hP.2, fun i => (M i).toEpigraph, fun i => ?_, fun i p => ?_⟩
  · have := hlim i
    simp only [lfppEpi_one] at this
    exact this
  · have h1 : M i p = expWeight ψ (dir i) E p := weyl_of_limits hψ (a := fun _ => 1) (fun _ => one_pos) h0 (hlim i) (dir i).continuous (fun ε hε => Eventually.of_forall fun n z => by
      rw [ContinuousMap.add_apply, add_sub_cancel_left, sub_self, abs_zero]; exact hε.le) (hM i) p
    rw [inv_one, ENNReal.ofReal_one, one_mul]
    exact ⟨h1.ge, h1.le⟩

/-- **the setting for one field gives the setting for the law** -/
theorem lim_law (hψ : 0 < ψ) (hdir : IsDir dir) {K : ℝ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → S} (hh : Measurable h) {φ : ℕ → S → C(Space d, ℝ)} (hφ : ∀ n, Measurable (φ n))
    {D E : S → LSCMetric (Space d)} (hE : Measurable E) (hD : ∀ A B : Set (Space d), IsCompact A → IsCompact B → Measurable fun s => setDist (D s) A B)
    (H : ∀ᵐ ω ∂P, Cmp K (D (h ω)).toExtMetric (E (h ω)).toExtMetric ∧ (E (h ω)).toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n (h ω))) atTop (𝓝 (E (h ω)).toEpigraph) ∧
      ∀ i, ∃ M : LSCMetric (Space d), M.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n (h ω) + dir i)) atTop (𝓝 M.toEpigraph)) :
    ∀ᵐ s ∂(P.map h), Set1 ψ K dir (D s) (E s) fun n => φ n s := by
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  -- the limit for the weight `1`
  have h1 : ∀ᵐ s ∂(P.map h), Tendsto (fun n => lfppEpi ψ 1 (φ n s)) atTop (𝓝 (E s).toEpigraph) :=
    ae_map_of_nullMeasurable hh.aemeasurable (measurableSet_tendsto_fun (fun n => (measurable_lfppEpi ψ 1).comp (hφ n)) (measurable_toEpi.comp hE)).nullMeasurableSet (H.mono fun ω hω => hω.2.2.1)
  have h2 : ∀ᵐ s ∂(P.map h), ¬ BadLen (E s) :=
    ae_map_of_metric hh hE.aemeasurable (p := fun D => ¬ BadLen D) (fun μ _ => (nullMeasurableSet_badLen μ).compl) (H.mono fun ω hω => (isLength_iff (barrier hω.2.2.1)).1 hω.2.1)
  have h3 : ∀ᵐ s ∂(P.map h), ∀ i, ∃ M : LSCMetric (Space d), M.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n s + dir i)) atTop (𝓝 M.toEpigraph) :=
    ae_all_iff.2 fun i => exists_length_law hh (φ := fun n s => φ n s + dir i) (fun n => (hφ n).add_const _) (H.mono fun ω hω => hω.2.2.2 i)
  have hE' : ∀ A B : Set (Space d), IsCompact A → IsCompact B → Measurable fun s => setDist (E s) A B := fun A B hA hB => (NonposCharge.Proofs.measurable_setDist hA hB).comp hE
  have hb : ∀ i n, IsCompact (Dir.bl d 1 i n) := Dir.isCompact_bl 1
  have h4 : ∀ᵐ s ∂(P.map h), (∀ i j n : ℕ, setDist (E s) (Dir.bl d 1 i n) (Dir.bl d 1 j n) ≤ ENNReal.ofReal K * setDist (D s) (Dir.bl d 1 i n) (Dir.bl d 1 j n)) ∧
      ∀ i j n : ℕ, setDist (D s) (Dir.bl d 1 i n) (Dir.bl d 1 j n) ≤ ENNReal.ofReal K * setDist (E s) (Dir.bl d 1 i n) (Dir.bl d 1 j n) := by
    refine ae_map_of_nullMeasurable hh.aemeasurable (MeasurableSet.nullMeasurableSet ?_) (H.mono fun ω hω => ⟨(le_iff_setDist hK0 ENNReal.ofReal_ne_top (E (h ω)).2.2).1 fun p => (hω.1 p.1 p.2).1, (le_iff_setDist hK0 ENNReal.ofReal_ne_top (D (h ω)).2.2).1 fun p => (hω.1 p.1 p.2).2⟩)
    simp only [setOf_and, setOf_forall]
    exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun n => measurableSet_le (hE' _ _ (hb _ _) (hb _ _)) ((hD _ _ (hb _ _) (hb _ _)).const_mul _)).inter
      (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun n => measurableSet_le (hD _ _ (hb _ _) (hb _ _)) ((hE' _ _ (hb _ _) (hb _ _)).const_mul _))
  filter_upwards [h1, h2, h3, h4] with s a1 a2 a3 a4
  exact ⟨fun x y => ⟨(le_iff_setDist hK0 ENNReal.ofReal_ne_top (E s).2.2).2 a4.1 (x, y), (le_iff_setDist hK0 ENNReal.ofReal_ne_top (D s).2.2).2 a4.2 (x, y)⟩, lim_of_limits hψ hdir ((isLength_iff (barrier a1)).2 a2) a1 a3⟩

end AlmostSureLFPP.Rul
