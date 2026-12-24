import ChargeContinuity.Q10aEv
import ChargeContinuity.A4Pin
import ChargeContinuity.P3Det
import ChargeContinuity.SkelQ

/-!
# The event of Proposition 6.1 is measurable and local

`main : Skel.StQ10a K` (no condition on `d`). Used: `StA4` (`A4.code_local`, `A4.restr_pinF`), `StA5`, `StA6` (`wdist_eq_intDist`), `StA7` (`ae_reg`).

* `weighted_local`: for an admissible `g`, a continuous `φ` and a compact `F ⊆ U`, the lsc function `(e^{tφ}·D_g)(·,·;F)` on `F × F` is a function of `g|_U` (Weyl rule: it is the internal distance of `D_{g+φ}`);
* `loc_twoEnt`: for every admissible field `g` and every `σ`-algebra `m` for which `g|_𝓥` is measurable, `TwoEnt (D_g) (E_g)` is up to a null set an event of `m`;
* (i) is the field pinned at `(z,r)`, `m = σ(g|_{𝓥(z,r)})` modulo constants; (ii) is `m` = all events.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible cylinder restr)
open NonposCharge (intDist weylMet LSCOn)
open ChargeContinuity.Skel
open scoped Distributions ENNReal

namespace ChargeContinuity.Q10a

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {t s χ χ' : ℝ} {D E : Distr d → LSCMetric (Space d)}

omit [NeZero d] in
/-- `(g + φ)|_U` is a function of `g|_U`, for a fixed `φ` -/
theorem restr_add {Ω : Type*} (m : MeasurableSpace Ω) {g : Ω → Distr d} {U : Opens (Space d)} (hm : Measurable[m, cylinder U] fun ω => restr U (g ω)) (φ : C(Space d, ℝ)) :
    Measurable[m, cylinder U] fun ω => restr U (addF (g ω) φ) := by
  refine (@AllChargeCovariance.ST.measurable_cylinder_iff (Space d) _ _ U Ω m _).2 fun ψ => ?_
  have h1 := (@AllChargeCovariance.ST.measurable_cylinder_iff (Space d) _ _ U Ω m _).1 hm ψ
  have e : (fun ω => restr U (addF (g ω) φ) ψ) = fun ω => restr U (g ω) ψ + ∫ x, φ x * AllChargeCovariance.Adm.ext U ψ x := funext fun ω => Rec.addF_apply (g ω) φ (AllChargeCovariance.Adm.ext U ψ)
  rw [e]; exact h1.add_const _

omit [NeZero d] in
theorem isAdmissible_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsAdmissible g P) (φ : C(Space d, ℝ)) : IsAdmissible (fun ω => addF (g ω) φ) P :=
  AllChargeCovariance.ST.IsAdmissible.add_cont hg (f := fun _ => φ) measurable_const

/-- **The weighted internal distance in a compact set is local**, with values -/
theorem weighted_local (hD : IsMetricAssignment K t χ D) {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P)
    {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {U : Opens (Space d)} (hFU : (F : Set (Space d)) ⊆ U) (hm : Measurable[m, cylinder U] fun ω => restr U (g ω)) {φ : Space d → ℝ} (hφ : Continuous φ) :
    ∃ e : Ω → LSCOn F, Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : Space d × Space d, A5.cval F (e ω, p) = wdist (D (g ω)).toExtMetric (ew t φ) F p.1 p.2 := by
  let φ' : C(Space d, ℝ) := ⟨φ, hφ⟩
  have ha := isAdmissible_add hg φ'
  obtain ⟨e, h1, h2⟩ := A4.code_local hD m P ha hF hFU (restr_add m hm φ')
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2, A4.ae_code_apply hD P ha, A7.ae_reg hD P g hg, hD.weyl P g hg] with ω a1 a2 a3 a4 p
  have hc : Continuous (ew t φ) := Real.continuous_exp.comp (hφ.const_mul t)
  have hpos : ∀ x, 0 < ew t φ x := fun _ => Real.exp_pos _
  have e1 : (D (addF (g ω) φ')).toExtMetric = weylMet (D (g ω)).toExtMetric (ew t φ) := ExtMetric.ext fun p => by
    rw [a3.weylMet_apply hc hpos]; exact a4 φ' p.1 p.2
  rw [A6.wdist_eq_intDist a3 hc hpos (eqOn_refl _ _), ← e1]
  refine A5.cval_eq (fun q => ?_) p
  rw [← a1]; exact a2 F hF q.1 q.2

/-- the closed set `inspC 0 1` -/
def KcC (d : ℕ) : Closeds (Space d) := ⟨Kc d, isClosed_Kc⟩

omit [NeZero d] in
theorem isCompact_Kc : IsCompact (Kc d) := A5.isCompact_cband _ _ _ _

/-- the exhaustion of `𝓥` as closed sets -/
abbrev Fc (d : ℕ) (n : ℕ) : Closeds (Space d) := A5.exhC (isOpen_insp (0 : Space d) 1) n

/-- the indices of the records: `(o,k)` is `(e^{tφ}D)(·,·;F)`, `φ = o` or `0`, `F = F_k` or `inspC`; `φ` is `(e^{sφ}E)(·,·;inspC)` -/
abbrev Ix (𝓛 : Finset (Space d → ℝ)) := (Option 𝓛 × Option ℕ) ⊕ 𝓛

/-- the compact set of a record -/
def Fi (𝓛 : Finset (Space d → ℝ)) : Ix 𝓛 → Closeds (Space d)
  | .inl (_, some n) => Fc d n
  | .inl (_, none) => KcC d
  | .inr _ => KcC d

/-- the exponent of a record -/
def wt {𝓛 : Finset (Space d → ℝ)} (o : Option 𝓛) : Space d → ℝ := o.elim 0 fun φ => φ

omit [NeZero d] in
theorem ew_nil (t : ℝ) (𝓛 : Finset (Space d → ℝ)) : ew t (wt (none : Option 𝓛)) = fun _ => 1 := ew_zero t

omit [NeZero d] in
theorem lsc_rec (𝓛 : Finset (Space d → ℝ)) (i : Ix 𝓛) : LowerSemicontinuous fun q : (∀ i, LSCOn (Fi 𝓛 i)) × (Space d × Space d) => A5.cval (Fi 𝓛 i) (q.1 i, q.2) :=
  (A5.lsc_cval (Fi 𝓛 i)).comp (g := fun q : (∀ i, LSCOn (Fi 𝓛 i)) × (Space d × Space d) => (q.1 i, q.2)) (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

/-- **Locality for every admissible field and every `σ`-algebra which knows it on `𝓥`.** -/
theorem loc_twoEnt (hD : IsMetricAssignment K t χ D) (hE : IsMetricAssignment K s χ' E) {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hle : m ≤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → Distr d} (hg : IsAdmissible g P) (hm : Measurable[m, cylinder ⟨insp 0 1, isOpen_insp 0 1⟩] fun ω => restr ⟨insp 0 1, isOpen_insp 0 1⟩ (g ω)) {𝓛 : Finset (Space d → ℝ)} (hc : ∀ φ ∈ 𝓛, Continuous φ)
    (A₀ g₀ b w : ℝ) : Sep.Loc P m {ω | TwoEnt (D (g ω)).toExtMetric (E (g ω)).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ b w} := by
  classical
  let V : Opens (Space d) := ⟨insp 0 1, isOpen_insp 0 1⟩
  have hFc : ∀ i, IsCompact (Fi 𝓛 i : Set (Space d)) := by rintro (⟨_, _ | n⟩ | _); exacts [isCompact_Kc, A5.isCompact_exh (isOpen_insp 0 1) n, isCompact_Kc]
  have hKV : Kc d ⊆ insp 0 1 := inspC_subset 0 one_pos
  have hFV : ∀ i, (Fi 𝓛 i : Set (Space d)) ⊆ V := by rintro (⟨_, _ | n⟩ | _); exacts [hKV, A5.exh_subset (isOpen_insp 0 1) n, hKV]
  have hw : ∀ o : Option 𝓛, Continuous (wt o) := by rintro (_ | φ); exacts [continuous_const, hc φ φ.2]
  -- the records
  let W : Ix 𝓛 → Ω → Space d × Space d → ℝ≥0∞ := Sum.elim (fun x ω p => wdist (D (g ω)).toExtMetric (ew t (wt x.1)) (Fi 𝓛 (.inl x)) p.1 p.2) fun φ ω p => wdist (E (g ω)).toExtMetric (ew s φ) (Fi 𝓛 (.inr φ)) p.1 p.2
  have hrec : ∀ i, ∃ e : Ω → LSCOn (Fi 𝓛 i), Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p, A5.cval (Fi 𝓛 i) (e ω, p) = W i ω p := by
    rintro (x | φ)
    · exact weighted_local hD m P hg (hFc _) (hFV _) hm (hw x.1)
    · exact weighted_local hE m P hg (hFc _) (hFV _) hm (hc φ φ.2)
  choose e he hv using hrec
  have hem : Measurable[m] fun ω i => e i ω := (@measurable_pi_iff _ _ _ m _ _).2 he
  let G : Ix 𝓛 → (∀ i, LSCOn (Fi 𝓛 i)) × (Space d × Space d) → ℝ≥0∞ := fun i q => A5.cval (Fi 𝓛 i) (q.1 i, q.2)
  let G₂ : (Space d → ℝ) → ℕ → (∀ i, LSCOn (Fi 𝓛 i)) × (Space d × Space d) → ℝ≥0∞ := fun φ n => if h : φ ∈ 𝓛 then G (.inl (some ⟨φ, h⟩, some n)) else 0
  let G₃ : (Space d → ℝ) → (∀ i, LSCOn (Fi 𝓛 i)) × (Space d × Space d) → ℝ≥0∞ := fun φ => if h : φ ∈ 𝓛 then G (.inl (some ⟨φ, h⟩, none)) else 0
  let G₄ : (Space d → ℝ) → (∀ i, LSCOn (Fi 𝓛 i)) × (Space d × Space d) → ℝ≥0∞ := fun φ => if h : φ ∈ 𝓛 then G (.inr ⟨φ, h⟩) else 0
  have l₂ : ∀ φ ∈ 𝓛, ∀ n, LowerSemicontinuous (G₂ φ n) := fun φ h n => by simp only [G₂, dite_eq_left h]; exact lsc_rec 𝓛 _
  have l₃ : ∀ φ ∈ 𝓛, LowerSemicontinuous (G₃ φ) := fun φ h => by simp only [G₃, dite_eq_left h]; exact lsc_rec 𝓛 _
  have l₄ : ∀ φ ∈ 𝓛, LowerSemicontinuous (G₄ φ) := fun φ h => by simp only [G₄, dite_eq_left h]; exact lsc_rec 𝓛 _
  obtain ⟨S, hS, hSe⟩ := loc_twoC hle P hem hc (g := fun n => G (.inl (none, some n))) (fun n => lsc_rec 𝓛 _) l₂ l₃ l₄ (C₀ := G (.inl (none, none))) (lsc_rec 𝓛 _) A₀ g₀ b w
  refine ⟨S, hS, eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [hSe, A7.ae_reg hD P g hg, ae_all_iff.2 hv] with ω a0 hR a1
  rw [← a0]
  refine (twoEnt_iff hR hc).trans (iff_of_eq ?_)
  have b1 : (fun (n : ℕ) (p : Space d × Space d) => wdist (D (g ω)).toExtMetric (fun _ => 1) (Fx d n) p.1 p.2) = fun n p => G (.inl (none, some n)) (fun i => e i ω, p) := funext fun n => funext fun p => by
    rw [← ew_nil t 𝓛]; exact (a1 (.inl (none, some n)) p).symm
  have b5 : (fun p : Space d × Space d => intDist (D (g ω)).toExtMetric (Kc d) p.1 p.2) = fun p => G (.inl (none, none)) (fun i => e i ω, p) := funext fun p => by
    rw [← wdist_one, ← ew_nil t 𝓛]; exact (a1 (.inl (none, none)) p).symm
  rw [b1, b5]
  refine forall_congr fun q => forall_congr fun _ => propext (exists_congr fun φ => and_congr_right fun hφ => ?_)
  have b2 : (fun (n : ℕ) (p : Space d × Space d) => wdist (D (g ω)).toExtMetric (ew t φ) (Fx d n) p.1 p.2) = fun n p => G₂ φ n (fun i => e i ω, p) := funext fun n => funext fun p => by
    simp only [G₂, dite_eq_left hφ]; exact (a1 (.inl (some ⟨φ, hφ⟩, some n)) p).symm
  have b3 : (fun p : Space d × Space d => wdist (D (g ω)).toExtMetric (ew t φ) (Kc d) p.1 p.2) = fun p => G₃ φ (fun i => e i ω, p) := funext fun p => by
    simp only [G₃, dite_eq_left hφ]; exact (a1 (.inl (some ⟨φ, hφ⟩, none)) p).symm
  have b4 : (fun p : Space d × Space d => wdist (E (g ω)).toExtMetric (ew s φ) (Kc d) p.1 p.2) = fun p => G₄ φ (fun i => e i ω, p) := funext fun p => by
    simp only [G₄, dite_eq_left hφ]; exact (a1 (.inr ⟨φ, hφ⟩) p).symm
  simp only [b2, b3, b4]

omit [NeZero d] in
/-- the pin is in `𝓥` -/
theorem pin_insp (hd : 0 < d) : tsupport (pinA d).toFun ⊆ insp 0 1 := fun x hx => by
  have h1 : 31 / 10 < ‖x - 0‖ ∧ ‖x - 0‖ < 33 / 10 := tsupport_pinA hd hx
  change 1 * (1 / 200) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 12
  constructor <;> linarith [h1.1, h1.2]

/-- **`StQ10`(a).** -/
theorem main (K : NoiseKernel d) : StQ10a K := by
  intro t s χt χs D E _ _ hD hE 𝓛 Y A₀ g₀ b v h𝓛
  have hc : ∀ φ ∈ 𝓛, Continuous φ := fun φ hφ => (h𝓛 φ hφ).smooth.continuous
  constructor
  · intro Ω _ P _ g hg z r hr
    exact loc_twoEnt hD hE (restrictionSigma_le_ambient hg.1 _) P (A4.isAdmissible_pinF (pinA d) z hr hg) (A4.restr_pinF (V := ⟨insp 0 1, isOpen_insp 0 1⟩) hr (pin_insp (NeZero.pos d)) (P3.aff_image_oband hr (1 / 200) 12).subset g) hc A₀ g₀ b v
  · intro P _ hP
    obtain ⟨S, hS, h⟩ := loc_twoEnt hD hE le_rfl P hP (AllChargeCovariance.ST.measurable_restr ⟨insp 0 1, isOpen_insp 0 1⟩ hP.1) hc A₀ g₀ b v
    exact hS.nullMeasurableSet.congr h.symm

end ChargeContinuity.Q10a
