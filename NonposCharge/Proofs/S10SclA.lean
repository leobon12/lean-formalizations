import NonposCharge.Proofs.S10CanD
import NonposCharge.Proofs.S10SysD

/-!
# Proposition 10.5, part `PartScaling`: dyadic affine maps and polycubes

`x ↦ z + 2^i x` with dyadic `z` and `i ∈ ℤ` maps polycubes to polycubes (`affPoly`). `pullFam` is the map `M ↦ (M^{z + 2^i F}(z + 2^i ·, z + 2^i ·))_F` of `∏_F LSC(F)`: it is continuous,
it is the change of coordinates for the families of locally regular metrics (`fam_affMet_one`), and it commutes with `inf_F` (`famMet_pullFam`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Scl

variable {d : ℕ}

/-- A cube with corners in `2^{-K}ℤ^d` is a finite union of grid cubes. -/
theorem box_eq_cubeUnion (K : ℤ) (a : Zd d) (N : ℕ) (hN : 0 < N) : ∃ T : Finset (ℤ × Zd d),
    {x : Space d | ∀ i, (2 : ℝ) ^ (-(K : ℝ)) * a i ≤ x i ∧ x i ≤ (2 : ℝ) ^ (-(K : ℝ)) * (a i + N)} = cubeUnion T := by
  classical
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℝ)) := Real.rpow_pos_of_pos two_pos _
  refine ⟨(Fintype.piFinset fun i => Finset.Ico (a i) (a i + N)).image fun w => (K, w), ?_⟩
  ext x
  simp only [cubeUnion, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Ico, mem_iUnion, exists_prop, mem_ofPred_eq, gridCube]
  constructor
  · intro hx
    let y : Fin d → ℝ := fun i => ((2 : ℝ) ^ (-(K : ℝ)))⁻¹ * x i
    have hy : ∀ i, x i = (2 : ℝ) ^ (-(K : ℝ)) * y i := fun i => by
      simp only [y]; rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
    have hy1 : ∀ i, (a i : ℝ) ≤ y i := fun i => by have := (hx i).1; rw [hy i] at this; exact le_of_mul_le_mul_left this h2
    have hy2 : ∀ i, y i ≤ a i + N := fun i => by have := (hx i).2; rw [hy i] at this; exact le_of_mul_le_mul_left this h2
    refine ⟨(K, fun i => min ⌊y i⌋ (a i + N - 1)), ⟨_, fun i => ⟨le_min (Int.le_floor.2 (hy1 i)) (by omega), ?_⟩, rfl⟩, fun i => ?_⟩
    · exact (min_le_right _ _).trans_lt (by omega)
    · dsimp only
      rw [hy i]
      refine ⟨mul_le_mul_of_nonneg_left ?_ h2.le, mul_le_mul_of_nonneg_left ?_ h2.le⟩
      · exact (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
      · rcases min_choice ⌊y i⌋ (a i + N - 1) with h | h <;> rw [h]
        · exact (Int.lt_floor_add_one _).le
        · push_cast; linarith [hy2 i]
  · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩ i
    dsimp only at hx
    have h3 : (a i : ℝ) ≤ w i := by exact_mod_cast (hw i).1
    have h4 : (w i : ℝ) + 1 ≤ a i + N := by have := (hw i).2; exact_mod_cast this
    exact ⟨(mul_le_mul_of_nonneg_left h3 h2.le).trans (hx i).1, (hx i).2.trans (mul_le_mul_of_nonneg_left h4 h2.le)⟩

/-- The ratio `2^i`. -/
abbrev rat (i : ℤ) : PosReal := twoPow (i : ℝ)

theorem image_gridCube (i s : ℤ) (v : Zd d) {z : Space d} (hz : IsDyadic z) : ∃ T : Finset (ℤ × Zd d), affE (rat i) z '' gridCube (s : ℝ) v = cubeUnion T := by
  obtain ⟨k, n, rfl⟩ := hz
  have h2 : (0 : ℝ) < 2 := two_pos
  -- the side is `2^{-(s-i)}`; the grid is `2^{-K}ℤ^d`, `K = max (s-i) k`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max (s - i) k = s - i + m := ⟨(max (s - i) k - (s - i)).toNat, by have := le_max_left (s - i) (k : ℤ); omega⟩
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, max (s - i) k = k + m' := ⟨(max (s - i) k - k).toNat, by have := le_max_right (s - i) (k : ℤ); omega⟩
  let K : ℤ := max (s - i) k
  have e1 : (2 : ℝ) ^ (i : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) = (2 : ℝ) ^ (-(K : ℝ)) * 2 ^ m := by
    rw [← Real.rpow_add h2, ← Real.rpow_natCast 2 m, ← Real.rpow_add h2]; congr 1
    simp only [K, hm]; push_cast; ring
  have e2 : (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ (-(K : ℝ)) * 2 ^ m' := by
    rw [← Real.rpow_natCast 2 m', ← Real.rpow_add h2]; congr 1
    simp only [K, hm']; push_cast; ring
  obtain ⟨T, hT⟩ := box_eq_cubeUnion K (fun l => 2 ^ m' * n l + 2 ^ m * v l) (2 ^ m) (pow_pos two_pos m)
  refine ⟨T, hT ▸ ?_⟩
  have hr : (0 : ℝ) < (2 : ℝ) ^ (i : ℝ) := Real.rpow_pos_of_pos h2 _
  ext y
  rw [mem_image_equiv]
  refine forall_congr' fun l => ?_
  have hs : ((affE (rat i) (latPt ((2 : ℝ) ^ (-(k : ℝ))) n)).symm y) l = ((2 : ℝ) ^ (i : ℝ))⁻¹ * (y l - (2 : ℝ) ^ (-(k : ℝ)) * n l) := rfl
  rw [hs, le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr, ← mul_assoc, ← mul_assoc, e1, e2]
  push_cast
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> nlinarith

theorem image_cubeUnion (i : ℤ) {z : Space d} (hz : IsDyadic z) (T : Finset (ℤ × Zd d)) :
    ∃ T' : Finset (ℤ × Zd d), affE (rat i) z '' cubeUnion T = cubeUnion T' := by
  classical
  choose f hf using fun q : ℤ × Zd d => image_gridCube i q.1 q.2 hz
  refine ⟨T.biUnion f, ?_⟩
  rw [cubeUnion, image_iUnion₂, cubeUnion, Finset.set_biUnion_biUnion]
  exact iUnion₂_congr fun q _ => hf q

/-- The map as a homeomorphism. -/
def affH (r : PosReal) (z : Space d) : Space d ≃ₜ Space d where
  toEquiv := affE r z
  continuous_toFun := continuous_affE r z
  continuous_invFun := by
    change Continuous fun y => (r : ℝ)⁻¹ • (y - z)
    fun_prop

/-- The polycube `z + 2^i F`. -/
def affPoly (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) : Polycube d :=
  ⟨⟨affE (rat i) z '' F, (affH (rat i) z).isClosedMap _ F.1.isClosed⟩, by
    obtain ⟨T, hT⟩ := F.2.1
    obtain ⟨T', hT'⟩ := image_cubeUnion i hz T
    exact ⟨T', by rw [← hT', ← hT]; rfl⟩, by
    have h := (affH (rat i) z).image_interior (F : Set (Space d))
    exact h ▸ F.2.2.image _ (affH (rat i) z).continuous.continuousOn⟩

theorem coe_affPoly (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) : (affPoly i hz F : Set (Space d)) = affE (rat i) z '' F := rfl

theorem rat_neg (i : ℤ) : ((rat (-i) : PosReal) : ℝ) = ((rat i : PosReal) : ℝ)⁻¹ := by
  change (2 : ℝ) ^ (((-i : ℤ) : ℝ)) = ((2 : ℝ) ^ (i : ℝ))⁻¹
  rw [Int.cast_neg, Real.rpow_neg zero_le_two]

/-- `-2^j z` is dyadic, `j ∈ ℕ₀`. -/
theorem isDyadic_back (j : ℕ) {z : Space d} (hz : IsDyadic z) : IsDyadic (-(((rat (j : ℤ)) : PosReal) : ℝ) • z) := by
  obtain ⟨k, n, rfl⟩ := hz
  refine ⟨k, fun l => -2 ^ j * n l, ?_⟩
  ext l
  change -((2 : ℝ) ^ (((j : ℤ)) : ℝ)) * ((2 : ℝ) ^ (-(k : ℝ)) * n l) = (2 : ℝ) ^ (-(k : ℝ)) * ((-2 ^ j * n l : ℤ) : ℝ)
  rw [Int.cast_natCast, Real.rpow_natCast]; push_cast; ring

theorem affPoly_surjective (j : ℕ) {z : Space d} (hz : IsDyadic z) : Function.Surjective (affPoly (-(j : ℤ)) hz) := fun G => by
  refine ⟨affPoly (j : ℤ) (isDyadic_back j hz) G, Subtype.ext (SetLike.coe_injective ?_)⟩
  change affE (rat (-(j : ℤ))) z '' (affE (rat (j : ℤ)) (-(((rat (j : ℤ)) : PosReal) : ℝ) • z) '' G) = G
  rw [image_image]
  have h : ∀ x, affE (rat (-(j : ℤ))) z (affE (rat (j : ℤ)) (-(((rat (j : ℤ)) : PosReal) : ℝ) • z) x) = x := fun x => by
    have hr := (rat (j : ℤ)).2.ne'
    rw [affE_apply, affE_apply, rat_neg, smul_add, smul_smul, smul_smul, mul_neg, inv_mul_cancel₀ hr]
    simp
  simp only [h, image_id']

/-! ### The map on families -/

/-- `F × F → (z + 2^i F)²`. -/
def affPair (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) (p : F.1 × F.1) : (affPoly i hz F).1 × (affPoly i hz F).1 :=
  (⟨affE (rat i) z p.1, mem_image_of_mem _ p.1.2⟩, ⟨affE (rat i) z p.2, mem_image_of_mem _ p.2.2⟩)

theorem continuous_affPair (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) : Continuous (affPair i hz F) :=
  (((continuous_affE _ z).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
    (((continuous_affE _ z).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem mem_symm (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) (y : (affPoly i hz F).1) : (affE (rat i) z).symm y ∈ F.1 := by
  obtain ⟨x, hx, h⟩ := y.2
  rw [← h, Equiv.symm_apply_apply]; exact hx

/-- The inverse of `affPair`. -/
def backPair (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) (p : (affPoly i hz F).1 × (affPoly i hz F).1) : F.1 × F.1 :=
  (⟨(affE (rat i) z).symm p.1, mem_symm i hz F p.1⟩, ⟨(affE (rat i) z).symm p.2, mem_symm i hz F p.2⟩)

theorem continuous_backPair (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) : Continuous (backPair i hz F) :=
  have h : Continuous (affE (rat i) z).symm := (affH (rat i) z).symm.continuous
  ((h.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk ((h.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem affPair_backPair (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) (p : (affPoly i hz F).1 × (affPoly i hz F).1) :
    affPair i hz F (backPair i hz F p) = p :=
  Prod.ext (Subtype.ext ((affE (rat i) z).apply_symm_apply _)) (Subtype.ext ((affE (rat i) z).apply_symm_apply _))

theorem backPair_affPair (i : ℤ) {z : Space d} (hz : IsDyadic z) (F : Polycube d) (p : F.1 × F.1) : backPair i hz F (affPair i hz F p) = p :=
  Prod.ext (Subtype.ext ((affE (rat i) z).symm_apply_apply _)) (Subtype.ext ((affE (rat i) z).symm_apply_apply _))

/-- `M ↦ (M^{z + 2^i F}(z + 2^i ·, z + 2^i ·))_F`. -/
def pullFam (i : ℤ) {z : Space d} (hz : IsDyadic z) (M : FamLSC d) : FamLSC d := fun F =>
  ⟨fun p => M (affPoly i hz F) (affPair i hz F p), (M (affPoly i hz F)).2.comp (continuous_affPair i hz F)⟩

theorem pullFam_apply (i : ℤ) {z : Space d} (hz : IsDyadic z) (M : FamLSC d) (F : Polycube d) (p : F.1 × F.1) :
    pullFam i hz M F p = M (affPoly i hz F) (affPair i hz F p) := rfl

theorem continuous_pullFam (i : ℤ) {z : Space d} (hz : IsDyadic z) : Continuous (pullFam i hz : FamLSC d → FamLSC d) := by
  have := S10Lim.metrizableSpace_famLSC (d := d)
  refine continuous_pi fun F => continuous_iff_seqContinuous.2 fun M M₀ hM => ?_
  obtain ⟨h1, h2⟩ := (lscOn_tendsto_iff _ _ _).1 (tendsto_pi_nhds.1 hM (affPoly i hz F))
  refine (lscOn_tendsto_iff F.1 _ _).2 ⟨fun p q hp => h1 _ _ (((continuous_affPair i hz F).tendsto q).comp hp), fun q => ?_⟩
  obtain ⟨p, hp, hlim⟩ := h2 (affPair i hz F q)
  refine ⟨fun n => backPair i hz F (p n), ?_, ?_⟩
  · have h3 := ((continuous_backPair i hz F).tendsto _).comp hp
    rwa [backPair_affPair] at h3
  · refine hlim.congr fun n => ?_
    simp only [Function.comp_apply, pullFam_apply, affPair_backPair]

theorem fam_affMet_one (i : ℤ) {z : Space d} (hz : IsDyadic z) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    (affMet 1 (rat i) z D).fam = pullFam i hz D.fam := by
  funext F
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [(affMet_isLocallyRegular hD _ _ z).fam_apply, affMet_intDist, Positive.val_one, ENNReal.ofReal_one, one_mul, pullFam_apply, hD.fam_apply]
  rfl

theorem famInf_pullFam (j : ℕ) {z : Space d} (hz : IsDyadic z) (M : FamLSC d) (x y : Space d) :
    famInf (pullFam (-(j : ℤ)) hz M) (x, y) = famInf M (affE (rat (-(j : ℤ))) z x, affE (rat (-(j : ℤ))) z y) := by
  apply le_antisymm
  · refine le_iInf fun G => ?_
    obtain ⟨F, rfl⟩ := affPoly_surjective j hz G
    refine le_iInf fun h1 => le_iInf fun h2 => ?_
    have h1' : x ∈ F.1 := by have := mem_symm _ hz F ⟨_, h1⟩; rwa [Equiv.symm_apply_apply] at this
    have h2' : y ∈ F.1 := by have := mem_symm _ hz F ⟨_, h2⟩; rwa [Equiv.symm_apply_apply] at this
    exact iInf_le_of_le F (iInf_le_of_le h1' (iInf_le_of_le h2' le_rfl))
  · exact le_iInf fun F => le_iInf fun h1 => le_iInf fun h2 =>
      iInf_le_of_le (affPoly _ hz F) (iInf_le_of_le (mem_image_of_mem _ h1) (iInf_le_of_le (mem_image_of_mem _ h2) le_rfl))

theorem famMet_pullFam (j : ℕ) {z : Space d} (hz : IsDyadic z) {M : FamLSC d} (hM : SupercriticalLQGUniqueness.IsExtMetric (famInf M)) :
    famMet (pullFam (-(j : ℤ)) hz M) = affMet 1 (rat (-(j : ℤ))) z (famMet M) := by
  have h : famInf (pullFam (-(j : ℤ)) hz M) = (affMet 1 (rat (-(j : ℤ))) z (famMet M)).dist := funext fun ⟨x, y⟩ => by
    rw [affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, famMet_apply hM, famInf_pullFam]; rfl
  refine ExtMetric.ext fun p => ?_
  rw [famMet_apply (h ▸ ExtMetric.isExtMetric _), h]

end NonposCharge.Proofs.S10Scl
