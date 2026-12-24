import SubcriticalLimit.SkelDef
import NonposCharge.Proofs.S15Tra
import NonposCharge.Proofs.S14Str
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S11FinA

/-!
# Scaling of the good edges

The exact similarity of the metric, as it is used for the tiles in the proof of Proposition 3.2 of the paper.

* `Good D Λ A`: the set of distributions `g` for which all edges at `0` cost at most `A` for `g`, for all `ζ ∈ Λ`. It is a Borel set (`measurableSet_Good`).
* `exists_setup_zoom`: for a level `l` and a vertex `v` there is a noise `S'` on the same probability space such that `X' = X_l(2^{-l}(v + ·))` and, almost surely, `v` is good at level `l` for `S` if and only if `X' ∈ Good`.
* `prob_Gd`, `prob_Gp`: the two parts of the statement. `nullMeasurableSet_Gd`, `nullMeasurableSet_Gp`: the events are measurable up to null sets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf)
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A01

variable {d : ℕ}

/-! ### The good set of distributions -/

/-- all edges at `0` cost at most `A` for the distribution `g`, for all `ζ ∈ Λ` -/
def Good (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) : Set (Distribution d) :=
  {g | ∀ ζ ∈ Λ, ∀ w : Zd d, LAdj 0 w → NonposCharge.intDist (D ζ g).toExtMetric (cbox 0 2) 0 (latPt 1 w) ≤ ENNReal.ofReal A}

theorem measurable_intDist_cbox {ζ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ q D) (z x y : Space d) (R : ℝ) :
    Measurable fun g => NonposCharge.intDist (D g).toExtMetric (cbox z R) x y := by
  have h : LowerSemicontinuous fun M : LSCMetric (Space d) => NonposCharge.intDist M.toExtMetric (cbox z R) x y :=
    (lsc_internal_joint (isCompact_cbox z R)).comp (g := fun M : LSCMetric (Space d) => (M, (x, y))) (by fun_prop)
  exact h.measurable.comp hD.strong.measurable

theorem measurableSet_Good {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} (h : IsFam Λ D) (A : ℝ) : MeasurableSet (Good D Λ A) := by
  have e : Good D Λ A = ⋂ ζ ∈ Λ, ⋂ w : Zd d, ⋂ _ : LAdj 0 w, {g | NonposCharge.intDist (D ζ g).toExtMetric (cbox 0 2) 0 (latPt 1 w) ≤ ENNReal.ofReal A} := by
    ext g; simp only [Good, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.biInter h.countable fun ζ hζ => MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_intDist_cbox (h.strong ζ hζ) _ _ _ _) measurable_const

/-! ### Geometry of the zoom -/

/-- the mesh as a positive number -/
def mshP (l : ℕ) : PosReal := ⟨msh l, msh_pos l⟩

theorem affE_image_cbox (r : PosReal) (z : Space d) (ρ : ℝ) : affE r z '' cbox 0 ρ = cbox z (ρ * r) := by
  ext y
  rw [Equiv.image_eq_preimage_symm]
  have hr : (0 : ℝ) < r := r.2
  refine forall_congr' fun i => ?_
  have e : ((affE r z).symm y) i = (r : ℝ)⁻¹ * (y i - z i) := rfl
  rw [e, PiLp.zero_apply, sub_zero, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_comm]

theorem affE_latPt (l : ℕ) (v w : Zd d) : affE (mshP l) (latPt (msh l) v) (latPt 1 w) = latPt (msh l) (v + w) := by
  ext i
  rw [affE_coord, latPt_apply, latPt_apply, latPt_apply]
  change msh l * _ + msh l * _ = _
  rw [Pi.add_apply]; push_cast; ring

theorem affE_zero' (r : PosReal) (z : Space d) : affE r z 0 = z := by rw [affE_apply, smul_zero, add_zero]

theorem ladj_add (v w : Zd d) : LAdj v (v + w) ↔ LAdj 0 w := by
  simp only [LAdj, Pi.add_apply, Pi.zero_apply, sub_add_cancel_left, zero_sub]

/-! ### The covariance -/

section Field
variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the zoomed field `X_l(2^{-l}(v + ·))` -/
def zoom (S : Setup K P) (l : ℕ) (v : Zd d) (ω : Ω) : Distribution d := affineComp (msh l) (latPt (msh l) v) (Xf S l ω)

/-- **Covariance**: the metric of `X_l`, seen from `2^{-l} v` at scale `2^{-l}`, is `2^{-l φ(ζ)}` times the metric of the zoomed field. -/
theorem ae_zoom_metric (hd : 3 ≤ d) (S : Setup K P) {ζ : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D) (l : ℕ) (v : Zd d) :
    ∀ᵐ ω ∂P, ∀ (U : Set (Space d)) (x y : Space d),
      NonposCharge.intDist (D (Xf S l ω)).toExtMetric (affE (mshP l) (latPt (msh l) v) '' U) (affE (mshP l) (latPt (msh l) v) x) (affE (mshP l) (latPt (msh l) v) y) =
        ENNReal.ofReal (msh l ^ phi d ζ) * NonposCharge.intDist (D (zoom S l v ω)).toExtMetric U x y := by
  have := S.isProbabilityMeasure
  have hη : IsLGFPlusCont (Xf S l) P := isLGFPlusCont_fineBelow hd S (l : ℝ≥0)
  have h0 : ∀ g : Distribution d, addConst g 0 = g := fun g => by
    have : ContinuousMap.const (Space d) (0 : ℝ) = 0 := rfl
    rw [addConst, addFun, this, ofCont_zero, add_zero]
  have hη' := hη.affine (msh_pos l) (latPt (msh l) v) 0
  simp only [h0] at hη'
  have hp : 0 < msh l ^ phi d ζ := Real.rpow_pos_of_pos (msh_pos l) _
  filter_upwards [hD.strong.covariance P _ hη _ (msh_pos l) (latPt (msh l) v), hD.strong.addConst P _ hη'] with ω h3 h4 U x y
  have he : affMet 1 (mshP l) (latPt (msh l) v) (D (Xf S l ω)).toExtMetric = affMet ⟨_, hp⟩ 1 0 (D (zoom S l v ω)).toExtMetric := by
    refine ExtMetric.ext fun ⟨a, b⟩ => ?_
    rw [affMet_apply, affMet_apply]
    change ENNReal.ofReal 1 * D (Xf S l ω) (latPt (msh l) v + msh l • a, latPt (msh l) v + msh l • b) =
      ENNReal.ofReal (msh l ^ phi d ζ) * D (zoom S l v ω) (0 + (1 : ℝ) • a, 0 + (1 : ℝ) • b)
    rw [add_comm (latPt _ _), add_comm (latPt _ _), h3, h4, ENNReal.ofReal_one, one_mul, one_smul, one_smul, zero_add, zero_add, Real.rpow_def_of_pos (msh_pos l), phi]
    congr 3
    ring
  have h5 := congrArg (fun M => NonposCharge.intDist M U x y) he
  simp only [affMet_intDist] at h5
  have e' : ∀ x : Space d, affE 1 0 x = x := fun x => by rw [affE_apply]; change 0 + (1 : ℝ) • x = x; simp
  simp only [e', image_id'] at h5
  rw [← h5]
  exact ((congrArg (· * _) ENNReal.ofReal_one).trans (one_mul _)).symm

/-- the edge cost at `(l, v)` is `2^{-lφ(ζ)}` times the cost of the edge at `0` of the zoomed field -/
theorem ae_ec (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (l : ℕ) (v : Zd d) :
    ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ w : Zd d, ec S D ζ l v (v + w) ω =
      ENNReal.ofReal (msh l ^ phi d ζ) * NonposCharge.intDist (D ζ (zoom S l v ω)).toExtMetric (cbox 0 2) 0 (latPt 1 w) := by
  refine (ae_ball_iff h.countable).2 fun ζ hζ => ?_
  filter_upwards [ae_zoom_metric hd S (h.strong ζ hζ) l v] with ω hω w
  have h1 := hω (cbox 0 2) 0 (latPt 1 w)
  rw [affE_image_cbox, affE_zero', affE_latPt] at h1
  exact h1

theorem ae_mem_Gd_iff (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) :
    ∀ᵐ ω ∂P, ω ∈ Gd S D Λ A l v ↔ zoom S l v ω ∈ Good D Λ A := by
  filter_upwards [ae_ec hd S h l v] with ω hω
  refine forall₂_congr fun ζ hζ => ?_
  have hp : 0 < msh l ^ phi d ζ := Real.rpow_pos_of_pos (msh_pos l) _
  have key : ∀ w : Zd d, ec S D ζ l v (v + w) ω ≤ ENNReal.ofReal (A * msh l ^ phi d ζ) ↔
      NonposCharge.intDist (D ζ (zoom S l v ω)).toExtMetric (cbox 0 2) 0 (latPt 1 w) ≤ ENNReal.ofReal A := fun w => by
    rw [hω ζ hζ w, mul_comm A, ENNReal.ofReal_mul hp.le, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top]
  constructor
  · exact fun H w hw => (key w).1 (H _ ((ladj_add v w).2 hw))
  · intro H v' hv'
    obtain ⟨w, rfl⟩ : ∃ w, v' = v + w := ⟨v' - v, by abel⟩
    exact (key w).2 (H w ((ladj_add v w).1 hv'))

/-! ### The law -/

/-- The zoomed field is, almost surely, the field `X` of another noise on the same probability space. -/
theorem exists_setup_zoom (hd : 3 ≤ d) (S : Setup K P) (l : ℕ) (v : Zd d) : ∃ S' : Setup K P,
    S'.W = (fun f => S.W (noiseSim (l : ℝ) (latPt (msh l) v) (LinearIsometryEquiv.refl ℝ (Space d)) f)) ∧ ∀ᵐ ω ∂P, zoom S l v ω = S'.Hfine ω := by
  have hs := Proofs.noise_scaling hd S (l : ℝ) (latPt (msh l) v) (LinearIsometryEquiv.refl ℝ (Space d))
  obtain ⟨S', hS'⟩ := Setup.exists_setup hs.1 K
  refine ⟨S', hS', ?_⟩
  filter_upwards [hs.2.2.2 (Nat.cast_nonneg l) S'.Hfine (hS' ▸ S'.fine)] with ω hω
  ext φ
  rw [hω φ, zoom, Xf, msh_eq_rpow, Real.toNNReal_natCast]
  rfl

theorem map_Hfine {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') : P.map S.Hfine = P'.map S'.Hfine := by
  have hm : Measurable fun q : C(Space d, ℝ) × C(Space d, ℝ) × Distribution d => q.2.2 := measurable_snd.comp measurable_snd
  have h := congrArg (fun μ => Measure.map (fun q : C(Space d, ℝ) × C(Space d, ℝ) × Distribution d => q.2.2) μ) (law_triple S S' 0)
  rw [Measure.map_map hm (measurable_triple S _), Measure.map_map hm (measurable_triple S' _)] at h
  exact h

/-- the zoomed field has the law of `X` -/
theorem map_zoom (hd : 3 ≤ d) (S : Setup K P) (l : ℕ) (v : Zd d) : P.map (zoom S l v) = P.map S.Hfine := by
  obtain ⟨S', -, h⟩ := exists_setup_zoom hd S l v
  rw [Measure.map_congr h, map_Hfine S S']

theorem measurable_zoom (hd : 3 ≤ d) (S : Setup K P) (l : ℕ) (v : Zd d) : Measurable (zoom S l v) := by
  have := S.isProbabilityMeasure
  exact Measurable.affineComp (isLGFPlusCont_fineBelow hd S (l : ℝ≥0)).1 _ _

theorem prob_Gd_eq (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) :
    P (Gd S D Λ A l v)ᶜ = P.map S.Hfine (Good D Λ A)ᶜ := by
  rw [← map_zoom hd S l v, Measure.map_apply (measurable_zoom hd S l v) (measurableSet_Good h A).compl]
  refine measure_congr ?_
  filter_upwards [ae_mem_Gd_iff hd S h A l v] with ω hω
  exact propext (not_congr hω)

/-- **`StA01`, first part.** -/
theorem prob_Gd (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) :
    P (Gd S D Λ A l v)ᶜ = pE S D Λ A := by
  rw [pE, prob_Gd_eq hd S h, prob_Gd_eq hd S h]

/-- `pE` depends on the noise `S` only through its kernel -/
theorem pE_eq (hd : 3 ≤ d) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)}
    (h : IsFam Λ D) (A : ℝ) : pE S D Λ A = pE S' D Λ A := by
  rw [pE, pE, prob_Gd_eq hd S h, prob_Gd_eq hd S' h, map_Hfine S S']

theorem nullMeasurableSet_Gd (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) :
    NullMeasurableSet (Gd S D Λ A l v) P := by
  refine ((measurable_zoom hd S l v) (measurableSet_Good h A)).nullMeasurableSet.congr ?_
  filter_upwards [ae_mem_Gd_iff hd S h A l v] with ω hω
  exact propext hω.symm

/-! ### Good⁺ -/

/-- the vertices `u` with `|u - 2v|_∞ ≤ 2` -/
def nbhd (v : Zd d) : Finset (Zd d) := Fintype.piFinset fun i => Finset.Icc (2 * v i - 2) (2 * v i + 2)

omit [NeZero d] in
theorem mem_nbhd {u v : Zd d} : u ∈ nbhd v ↔ WithinInf 2 u (2 • v) := by
  simp only [nbhd, Fintype.mem_piFinset, Finset.mem_Icc, WithinInf, Pi.smul_apply, abs_le, nsmul_eq_mul, Nat.cast_ofNat]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [NeZero d] in
theorem card_nbhd (v : Zd d) : (nbhd v).card = 5 ^ d := by
  have h : ∀ i, (Finset.Icc (2 * v i - 2) (2 * v i + 2)).card = 5 := fun i => by rw [Int.card_Icc]; ring_nf; rfl
  rw [nbhd, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem Gp_eq (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (l : ℕ) (v : Zd d) :
    Gp S D Λ A l v = Gd S D Λ A l v ∩ ⋂ u ∈ nbhd v, Gd S D Λ A (l + 1) u := by
  ext ω; simp only [Gp, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_nbhd]

theorem nullMeasurableSet_Gp (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) :
    NullMeasurableSet (Gp S D Λ A l v) P := by
  rw [Gp_eq]
  exact (nullMeasurableSet_Gd hd S h A l v).inter (Finset.nullMeasurableSet_biInter _ fun u _ => nullMeasurableSet_Gd hd S h A (l + 1) u)

/-- **`StA01`, second part.** -/
theorem prob_Gp (hd : 3 ≤ d) (S : Setup K P) {Λ : Set ℝ} {D : ℝ → Distribution d → LSCMetric (Space d)} (h : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) :
    P (Gp S D Λ A l v)ᶜ ≤ (1 + 5 ^ d) * pE S D Λ A := by
  rw [Gp_eq, compl_inter, compl_iInter₂, add_mul, one_mul]
  refine (measure_union_le _ _).trans (add_le_add (prob_Gd hd S h A l v).le ((measure_biUnion_finset_le _ _).trans ?_))
  rw [Finset.sum_congr rfl fun u _ => prob_Gd hd S h A (l + 1) u, Finset.sum_const, card_nbhd, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-- **`StA01` Scaling**, both parts: the statement `Skel.StA01`. -/
theorem main (hd : 3 ≤ d) (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)) (h : IsFam Λ D)
    (A : ℝ) (l : ℕ) (v : Zd d) : P (Gd S D Λ A l v)ᶜ = pE S D Λ A ∧ P (Gp S D Λ A l v)ᶜ ≤ (1 + 5 ^ d) * pE S D Λ A :=
  ⟨prob_Gd hd S h A l v, prob_Gp hd S h A l v⟩

end Field
end SubcriticalLimit.A01
