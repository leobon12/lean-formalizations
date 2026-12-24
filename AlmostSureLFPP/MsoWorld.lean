import AlmostSureLFPP.MsoSite
import AlmostSureLFPP.MnhMesh

/-!
# Step B5, part 7: lower bounds for the crossing costs of `D`, from ONE world

`Bad D m J R s`: at some mesh point the shells of more than a third of the levels of `J` cost less than `s` for `D_g`: a Borel set of fields `g`.
`d_low_world`: for one fixed world, whose cutoffs at the depths `w₀ + j` have many good levels, `P(h ∈ Bad … 2^{-Am}) ≤ C R^d 2^{-m}`, with constants which depend on that world.
The bound is about the law of `h` only, which is the same for all worlds; so the dependence does no harm (`MsoMain`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw sphereAvg)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

/-- at some mesh point more than a third of the levels of `J` have a shell which costs less than `s` -/
def Bad (D : Distribution d → LSCMetric (Space d)) (m : ℕ) (J : Finset ℕ) (R s : ℝ) : Set (Distribution d) :=
  {g | ∃ z ∈ mesh d m ∩ cbox 0 R, ∃ S ∈ J.powerset, 1 / 3 * (J.card : ℝ) < S.card ∧ ∀ j ∈ S, ¬ ENNReal.ofReal s ≤ cr (D g).toExtMetric z (rad j)}

theorem exists_mesh_finset (d m : ℕ) {R : ℝ} (hR : 1 ≤ R) : ∃ G : Finset (Space d), (G : Set (Space d)) = mesh d m ∩ cbox 0 R ∧ (G.card : ℝ) ≤ 201 ^ d * R ^ d * (2 ^ m) ^ d := by
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have e : (1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) / 100 = (100 * 2 ^ m)⁻¹ := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; field_simp
  obtain ⟨G, h1, h2⟩ := Mnh.exists_finset (d := d) (t := (1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) / 100) (ρ := R) (by positivity) (by linarith) 0
  refine ⟨G, by rw [h1, mesh_eq], h2.trans ?_⟩
  rw [← mul_pow, ← mul_pow, e, div_inv_eq_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  nlinarith [mul_le_mul hR hp zero_le_one (by linarith)]

theorem measurableSet_bad {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (m : ℕ) (J : Finset ℕ) {R : ℝ} (hR : 1 ≤ R) (s : ℝ) : MeasurableSet (Bad D m J R s) := by
  obtain ⟨G, hG, -⟩ := exists_mesh_finset d m hR
  have e : Bad D m J R s = ⋃ z ∈ G, ⋃ S ∈ J.powerset, {g | 1 / 3 * (J.card : ℝ) < S.card ∧ ∀ j ∈ S, ¬ ENNReal.ofReal s ≤ cr (D g).toExtMetric z (rad j)} := by
    ext g
    simp only [Bad, ← hG, mem_iUnion, exists_prop, Finset.mem_coe, mem_ofPred_eq]
  rw [e]
  refine G.measurableSet_biUnion fun z _ => J.powerset.measurableSet_biUnion fun S _ => ?_
  refine (MeasurableSet.const _).inter ?_
  have e2 : {g : Distribution d | ∀ j ∈ S, ¬ ENNReal.ofReal s ≤ cr (D g).toExtMetric z (rad j)} = ⋂ j ∈ S, {g | ¬ ENNReal.ofReal s ≤ cr (D g).toExtMetric z (rad j)} := by ext g; simp
  change MeasurableSet {g : Distribution d | ∀ j ∈ S, ¬ ENNReal.ofReal s ≤ cr (D g).toExtMetric z (rad j)}
  rw [e2]
  exact S.measurableSet_biInter fun j _ => (measurableSet_le measurable_const (measurable_cr_D hD z (rad j))).compl

theorem exp_le_two {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : Real.exp (-x) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) (le_trans ?_ (Real.exp_le_exp.2 h))
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ two_pos.le (by have := Real.exp_one_gt_d9; linarith) n

theorem exists_rate {x : ℝ} (hx : 0 < x) : ∃ A : ℝ, 0 < A ∧ (2 : ℝ) ^ (-A) ≤ x := by
  refine ⟨max 1 (-Real.log x / Real.log 2), by positivity, ?_⟩
  rw [← Real.log_le_log_iff (by positivity) hx, Real.log_rpow two_pos, neg_mul, neg_le, ← div_le_iff₀ (Real.log_pos one_lt_two)]
  exact le_max_right _ _

/-- if fewer than `|S|` levels of `J ⊇ S` are not good, one level of `S` is good -/
theorem exists_level_of {J S : Finset ℕ} (hS : S ⊆ J) {p : ℕ → Prop} (h : ({j | j ∈ J ∧ ¬ p j}.ncard : ℝ) < S.card) : ∃ j ∈ S, p j := by
  by_contra! h1
  have h2 : (S : Set ℕ) ⊆ {j | j ∈ J ∧ ¬ p j} := fun j hj => ⟨hS hj, h1 j hj⟩
  have h3 := ncard_le_ncard h2 (J.finite_toSet.subset fun j hj => hj.1)
  rw [ncard_coe_finset] at h3
  exact absurd h (not_lt.2 (by exact_mod_cast h3))

theorem d_low_world [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ}
    (ho : W.Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {w₀ Λ C₀ : ℝ} (hw : 0 ≤ w₀) (hΛ : 0 < Λ) (hC₀ : 0 < C₀)
    (H : ∀ (R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m) → 1 / 4 * m ≤ (J.card : ℝ) →
      P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, 1 / 3 * J.card < ({j | j ∈ J ∧ ¬ (Tst.pkg Λ).At ψ q a (w₀ + j) (W.M D ω) (W.T o ψ a (w₀ + j) ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C₀ * R ^ d * (2 : ℝ) ^ (-(1 * (m : ℝ))))) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ m → 1 ≤ R → R ≤ 2 ^ (m + 1) → (∀ j ∈ J, j ≤ m) → 1 / 4 * m ≤ (J.card : ℝ) →
      normLGFLaw d (Bad D m J R ((2 : ℝ) ^ (-(A * m)))) ≤ ENNReal.ofReal (C * R ^ d * ((2 : ℝ) ^ m)⁻¹) := by
  classical
  have hψ := psi_pos hD
  obtain ⟨V, hV, HV⟩ := sph_tail (d := d) hd
  obtain ⟨c₁, C₁, hc₁, hC₁, H1⟩ := tailF_cut hd W ho (dep w₀) 2
  -- the slope
  let β : ℝ := 1 + (V + 1 / c₁) * (d + 2)
  have hβ1 : 1 ≤ β := le_add_of_nonneg_right (by positivity)
  have hβV : V * (d + 2) ≤ β ^ 2 := by
    have h1 : V * (d + 2) ≤ β := by simp only [β]; nlinarith [show 0 ≤ 1 / c₁ * ((d : ℝ) + 2) by positivity]
    nlinarith
  have hβc : (d : ℝ) + 2 ≤ c₁ * β := by
    have h1 : 1 / c₁ * ((d : ℝ) + 2) ≤ β := by simp only [β]; nlinarith [show 0 ≤ V * ((d : ℝ) + 2) by positivity]
    have h2 := mul_le_mul_of_nonneg_left h1 hc₁.le
    rwa [← mul_assoc, mul_one_div_cancel hc₁.ne', one_mul] at h2
  let K : ℝ := Λ⁻¹ * Λ⁻¹ * (a (dep w₀))⁻¹
  have hK : 0 < K := by have := ha (dep w₀); positivity
  obtain ⟨A, hA, hA'⟩ := exists_rate (x := min K 1 * (2 : ℝ) ^ (-|ψ * q|) * Real.exp (-(2 * (ψ * β)))) (by positivity)
  refine ⟨A, C₀ + 201 ^ d * (2 + C₁), hA, by positivity, fun R m J hm hR hRm hJ hc => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨G, hG, hGc⟩ := exists_mesh_finset d m hR
  rw [← law_h (P := P) hd W (measurableSet_bad hD m J hR _)]
  choose W' hk hlev using fun (z : Space d) (j : ℕ) => Slf.exists_level hd P W z j
  let B₀ : Set Ω := {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, 1 / 3 * J.card < ({j | j ∈ J ∧ ¬ (Tst.pkg Λ).At ψ q a (w₀ + j) (W.M D ω) (W.T o ψ a (w₀ + j) ω) z j}.ncard : ℝ)}
  let E₁ : Space d → ℕ → Set Ω := fun z j => {ω | sphereAvg (W.h ω) (rad j) z < -(β * m)}
  let E₂ : Space d → ℕ → Set Ω := fun z j => {ω | ∃ x ∈ cbox 0 2, (W' z j).cut o (dep w₀) ω x < -(β * m)}
  -- the bound of one site
  have hN : (((d + 2) * m : ℕ) : ℝ) = ((d : ℝ) + 2) * m := by push_cast; ring
  have b1 : ∀ z ∈ G, ∀ j ∈ J, P (E₁ z j ∪ E₂ z j) ≤ ENNReal.ofReal ((2 + C₁) * ((2 : ℝ) ^ ((d + 2) * m))⁻¹) := fun z hz j hj => by
    have hz' : z ∈ cbox (0 : Space d) (2 ^ (m + 1)) := fun i => ((hG ▸ Finset.mem_coe.2 hz : z ∈ mesh d m ∩ cbox 0 R).2 i).trans hRm
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · have h1 := law_h (P := P) hd W (S := {g | sphereAvg g (rad j) z < -(β * m)}) (measurableSet_lt (HigherDimLQGMetric.measurable_sphereAvg_left _ _) measurable_const)
      refine h1.le.trans ((HV m j z hm (hJ j hj) hz' β (by linarith)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_two ?_) two_pos.le)))
      rw [hN, le_div_iff₀ hV]
      nlinarith
    · have h1 := law_cut (P := P) (P' := P) hd W (W' z j) (hk z j).symm ho (dep_le_one hw) (isOpen_low (d := d) 2 (β * m)).measurableSet
      refine h1.ge.trans ((H1 (β * m) (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_two ?_) hC₁.le)))
      rw [hN]; nlinarith
  have hJc : (J.card : ℝ) ≤ 2 ^ m := by
    have h1 : J.card ≤ m + 1 := by simpa using Finset.card_le_card (show J ⊆ Finset.range (m + 1) from fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (hJ j hj)))
    exact_mod_cast h1.trans Nat.lt_two_pow_self
  have b2 : P (⋃ z ∈ G, ⋃ j ∈ J, E₁ z j ∪ E₂ z j) ≤ ENNReal.ofReal (201 ^ d * (2 + C₁) * R ^ d * ((2 : ℝ) ^ m)⁻¹) := by
    calc P (⋃ z ∈ G, ⋃ j ∈ J, E₁ z j ∪ E₂ z j) ≤ ∑ z ∈ G, ∑ j ∈ J, P (E₁ z j ∪ E₂ z j) := (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ z ∈ G, ∑ j ∈ J, ENNReal.ofReal ((2 + C₁) * ((2 : ℝ) ^ ((d + 2) * m))⁻¹) := Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j hj => b1 z hz j hj
      _ = ENNReal.ofReal (G.card * (J.card * ((2 + C₁) * ((2 : ℝ) ^ ((d + 2) * m))⁻¹))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (G.card : ℝ) * (J.card * ((2 + C₁) * ((2 : ℝ) ^ ((d + 2) * m))⁻¹)) ≤ (201 ^ d * R ^ d * (2 ^ m) ^ d) * (2 ^ m * ((2 + C₁) * ((2 : ℝ) ^ ((d + 2) * m))⁻¹)) := by gcongr
          _ = _ := by
            have e : (2 : ℝ) ^ ((d + 2) * m) = (2 ^ m) ^ d * 2 ^ m * 2 ^ m := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
            rw [e]; field_simp
  -- outside the exceptional sets
  have hall : ∀ᵐ ω ∂P, W.h ω ∈ Bad D m J R ((2 : ℝ) ^ (-(A * m))) → ω ∈ B₀ ∪ ⋃ z ∈ G, ⋃ j ∈ J, E₁ z j ∪ E₂ z j := by
    have hlev' : ∀ᵐ ω ∂P, ∀ z ∈ G, ∀ j ∈ J, lvl ψ q a (w₀ + j) (W.M D ω) (W.T o ψ a (w₀ + j) ω) z j (sphereAvg (W.h ω) (rad j) z) = ((W' z j).M D ω, (W' z j).T o ψ a (w₀ + j - j) ω) :=
      (Filter.eventually_all_finset G).2 fun z _ => (Filter.eventually_all_finset J).2 fun j _ => hlev z j ψ q D hD o ρ₀ ho a ha (w₀ + j) (Or.inr (by linarith))
    filter_upwards [hlev', ST.ae_isLength hD P W.h W.isNormalizedLGF, Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω g1 g2 g3
    rintro ⟨z, hz, S, hS, hSc, hbad⟩
    by_contra hω
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hω
    obtain ⟨k1, k2⟩ := hω
    have k3 : ({j | j ∈ J ∧ ¬ (Tst.pkg Λ).At ψ q a (w₀ + j) (W.M D ω) (W.T o ψ a (w₀ + j) ω) z j}.ncard : ℝ) ≤ 1 / 3 * J.card := not_lt.1 fun h => k1 ⟨z, hz, h⟩
    obtain ⟨j, hj, hAt⟩ := exists_level_of (Finset.mem_powerset.1 hS) (k3.trans_lt hSc)
    have hzG : z ∈ G := Finset.mem_coe.1 (hG ▸ hz)
    have hjJ := Finset.mem_powerset.1 hS hj
    obtain ⟨k4, k5⟩ := k2 z hzG j hjJ
    have k4' : -(β * m) ≤ sphereAvg (W.h ω) (rad j) z := not_lt.1 k4
    have k5' : ∀ x ∈ cbox (0 : Space d) 2, -(β * m) ≤ (W' z j).cut o (dep w₀) ω x := fun x hx => not_lt.1 fun h => k5 ⟨x, hx, h⟩
    have k6 := congrArg Prod.snd (g1 z hzG j hjJ)
    simp only [lvl, add_sub_cancel_right] at k6
    have k7 := site_low ha hΛ (D := W.M D ω) (T := W.T o ψ a (w₀ + j) ω) g2 (eucCont_of g3) (NonposCharge.pathMet_isLength ψ _) (eucCont_T ψ _) hAt k6 (le_cr_path hψ (ha (dep w₀)) k5')
    refine hbad j hj (le_trans (ENNReal.ofReal_le_ofReal ?_) k7)
    -- numbers
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast hJ j hjJ
    have n1 : (2 : ℝ) ^ (-(A * m)) = ((2 : ℝ) ^ (-A)) ^ m := by rw [← neg_mul]; exact Real.rpow_mul_natCast two_pos.le _ _
    have n2 : (2 : ℝ) ^ (-(|ψ * q| * m)) = ((2 : ℝ) ^ (-|ψ * q|)) ^ m := by rw [← neg_mul]; exact Real.rpow_mul_natCast two_pos.le _ _
    have n3 : Real.exp (-(2 * (ψ * β) * m)) = Real.exp (-(2 * (ψ * β))) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
    have n4 : (min K 1) ^ m ≤ K := (pow_le_of_le_one (by positivity) (min_le_right _ _) (by omega)).trans (min_le_left _ _)
    have n5 : (2 : ℝ) ^ (-(|ψ * q| * m)) ≤ 2 ^ (-(ψ * q * j)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) j.cast_nonneg).trans (mul_le_mul_of_nonneg_left hjm (abs_nonneg _))
    calc (2 : ℝ) ^ (-(A * m)) ≤ (min K 1 * (2 : ℝ) ^ (-|ψ * q|) * Real.exp (-(2 * (ψ * β)))) ^ m := by rw [n1]; exact pow_le_pow_left₀ (by positivity) hA' m
      _ = (min K 1) ^ m * 2 ^ (-(|ψ * q| * m)) * Real.exp (-(2 * (ψ * β) * m)) := by rw [mul_pow, mul_pow, n2, n3]
      _ ≤ K * 2 ^ (-(ψ * q * j)) * (Real.exp (-(ψ * (β * m))) * Real.exp (ψ * sphereAvg (W.h ω) (rad j) z)) := by
        rw [← Real.exp_add]
        refine mul_le_mul (mul_le_mul n4 n5 (by positivity) hK.le) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left k4' hψ.le]
      _ = _ := by simp only [K]; ring
  refine (measure_mono_ae hall).trans ((measure_union_le _ _).trans ((add_le_add (H R m J hR hJ hc) b2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast]; ring

end AlmostSureLFPP.Mso
