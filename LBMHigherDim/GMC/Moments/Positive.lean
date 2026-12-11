import LBMHigherDim.GMC.Moments.Cubes
import LQGMetric.Dimension.GMCMomentPos2Ros

/-!
# Positive moments of real order (blueprint L1, Thm L1.17), for a log-correlated family

Route of Berestycki–Powell Thm 3.23 as formalized in LQGMetric (`DGMC.LogCorr.exists_uniform_moment`, d = 2), in every
dimension: split `[0,1)^d` into the `N^d` cubes of side `1/N` and these into the `2^d` parity classes; Kahane's inequality
(`lintegral_chaosMass_rpow_le`, with an additive constant) compares one class with **independent** copies of the field at
level `Nε` on the unit cube (`IsCGField.pi`); the Rosenthal-type bound LQGMetric `DGMC.integral_sum_pi_rpow_le` closes the
recursion `a(ε) ≤ θ_N a(Nε) + D_N` with `θ_N = O(N^{−(q−1)(d − βq/2)}) → 0`. No induction on `⌈q⌉` is needed
(DEVIATION from the blueprint's product-moment proof; same statement).

Main results: `IsLogCorrFamily.lintegral_chaosMass_unitCube_rpow_bdd` (`sup_{ε ∈ (0,1]} E M_ε([0,1)^d)^q < ∞` for
`1 ≤ q`, `βq < 2d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Rosenthal-type bound in `[0, ∞]`** (from LQGMetric `DGMC.integral_sum_pi_rpow_le`). -/
theorem lintegral_sum_pi_rpow_le [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {A : Ω → ℝ≥0∞}
    (hAm : Measurable A) (hfin : ∀ᵐ ω ∂P, A ω < ⊤) {q : ℝ} (hq : 1 ≤ q) (hAq : ∫⁻ ω, A ω ^ q ∂P < ⊤) :
    ∫⁻ ω', (∑ u, A (ω' u)) ^ q ∂(Measure.pi fun _ : ι => P) ≤ ENNReal.ofReal
      (2 ^ q * ((Fintype.card ι : ℝ) * (∫⁻ ω, A ω ^ q ∂P).toReal) +
        2 ^ q * ((Fintype.card ι : ℝ) * (∫⁻ ω, A ω ∂P).toReal) *
          (2 ^ q * ((Fintype.card ι : ℝ) * (∫⁻ ω, A ω ∂P).toReal + 1)) ^ (q - 1)) := by
  classical
  have hq0 : 0 ≤ q := by linarith
  set a : Ω → ℝ := fun ω => (A ω).toReal
  have ham : Measurable a := hAm.ennreal_toReal
  have ha0 : ∀ ω, 0 ≤ a ω := fun ω => ENNReal.toReal_nonneg
  have hpow : ∀ᵐ ω ∂P, A ω ^ q = ENNReal.ofReal (a ω ^ q) := hfin.mono fun ω h => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (ha0 ω) hq0, ENNReal.ofReal_toReal h.ne]
  have haq : Integrable (fun ω => a ω ^ q) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable (ham.pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω => Real.rpow_nonneg (ha0 ω) _)).1 ?_
    rw [← lintegral_congr_ae hpow]; exact hAq.ne
  have hint1 : (∫⁻ ω, A ω ∂P).toReal = ∫ ω, a ω ∂P := by
    rw [integral_toReal hAm.aemeasurable hfin]
  have hintq : (∫⁻ ω, A ω ^ q ∂P).toReal = ∫ ω, a ω ^ q ∂P := by
    rw [lintegral_congr_ae hpow, ← ofReal_integral_eq_lintegral_ofReal haq
      (Eventually.of_forall fun ω => Real.rpow_nonneg (ha0 ω) _), ENNReal.toReal_ofReal
      (integral_nonneg fun ω => Real.rpow_nonneg (ha0 ω) _)]
  set Q := Measure.pi fun _ : ι => P
  have hpres : ∀ u : ι, MeasurePreserving (fun ω' : ι → Ω => ω' u) Q P := fun u =>
    measurePreserving_eval (fun _ : ι => P) u
  have hfin' : ∀ᵐ ω' ∂Q, ∀ u, A (ω' u) < ⊤ :=
    ae_all_iff.2 fun u => (hpres u).quasiMeasurePreserving.ae hfin
  have hF : ∀ᵐ ω' ∂Q, (∑ u, A (ω' u)) ^ q = ENNReal.ofReal ((∑ u, a (ω' u)) ^ q) := hfin'.mono fun ω' h => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun u _ => ha0 _) hq0, ENNReal.ofReal_sum_of_nonneg
      fun u _ => ha0 _]
    congr 1
    exact Finset.sum_congr rfl fun u _ => (ENNReal.ofReal_toReal (h u).ne).symm
  have hFint : Integrable (fun ω' : ι → Ω => (∑ u, a (ω' u)) ^ q) Q := by
    have hb : ∀ ω' : ι → Ω, (∑ u, a (ω' u)) ^ q ≤ (Fintype.card ι : ℝ) ^ (q - 1) * ∑ u, a (ω' u) ^ q :=
      fun ω' => by
      have := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset ι) (fun u => a (ω' u)) hq
      simpa [abs_of_nonneg (ha0 _)] using this
    have hsum : Integrable (fun ω' : ι → Ω => (Fintype.card ι : ℝ) ^ (q - 1) * ∑ u, a (ω' u) ^ q) Q :=
      (integrable_finsetSum Finset.univ fun u _ =>
        LQGMetric.DGMC.integrable_comp_eval (ham.pow_const q) haq u).const_mul _
    refine Integrable.mono' hsum ?_ (Eventually.of_forall fun ω' => ?_)
    · exact ((Finset.measurable_sum _ fun u _ => ham.comp (measurable_pi_apply u)).pow_const q).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun u _ => ha0 _) _)]
      exact hb ω'
  rw [lintegral_congr_ae hF, ← ofReal_integral_eq_lintegral_ofReal hFint
    (Eventually.of_forall fun ω' => Real.rpow_nonneg (Finset.sum_nonneg fun u _ => ha0 _) _), hint1, hintq]
  exact ENNReal.ofReal_le_ofReal (LQGMetric.DGMC.integral_sum_pi_rpow_le ham ha0 hq haq)

section Group

variable {d : ℕ}

/-- `φ_κ(u) = N⁻¹(κ + u)` for `κ ∈ ℕ^d`. -/
noncomputable def cubeMapNat (N : ℕ) (κ : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  affMap (WithLp.toLp 2 fun i => (N : ℝ)⁻¹ * (κ i : ℝ)) (N : ℝ)⁻¹

/-- `k ↦ (k_i : ℕ)_i`. -/
def natVec {N : ℕ} (k : Fin d → Fin N) : Fin d → ℕ := fun i => (k i : ℕ)

theorem cubeMap_eq_cubeMapNat (N : ℕ) (k : Fin d → Fin N) : cubeMap N k = cubeMapNat N (natVec k) := rfl

theorem natVec_injective (N : ℕ) : Function.Injective (natVec (d := d) (N := N)) := fun k k' h => by
  funext i; exact Fin.ext (congrFun h i)

theorem continuous_cubeMapNat_uncurry (N : ℕ) :
    Continuous fun p : (Fin d → ℕ) × EuclideanSpace ℝ (Fin d) => cubeMapNat N p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun κ => by
    simpa [cubeMapNat] using continuous_affMap (WithLp.toLp 2 fun i => (N : ℝ)⁻¹ * (κ i : ℝ)) (N : ℝ)⁻¹

/-- The index `κ ↦ (κ_i mod N)_i`. -/
def modIdx (N : ℕ) [NeZero N] (κ : Fin d → ℕ) : Fin d → Fin N := fun i => ⟨κ i % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem modIdx_natVec (N : ℕ) [NeZero N] (k : Fin d → Fin N) : modIdx N (natVec k) = k := by
  funext i; exact Fin.ext (Nat.mod_eq_of_lt (k i).2)

theorem cubeMap_mem_closedCube {N : ℕ} (hN : 0 < N) (k : Fin d → Fin N) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ closedCube d) : cubeMap N k u ∈ closedCube d := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro i
  rw [cubeMap_apply]
  have hk : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (k i).2
  have h0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · exact mul_nonneg (inv_nonneg.2 hN'.le) (by linarith [(hu i).1])
  · rw [inv_mul_le_one₀ hN']; linarith [(hu i).2]

theorem norm_cubeCorner_le {N : ℕ} (hN : 0 < N) (k : Fin d → Fin N) :
    ‖(WithLp.toLp 2 fun i => (N : ℝ)⁻¹ * ((k i : ℕ) : ℝ) : EuclideanSpace ℝ (Fin d))‖ ≤ Real.sqrt d := by
  have : (WithLp.toLp 2 fun i => (N : ℝ)⁻¹ * ((k i : ℕ) : ℝ) : EuclideanSpace ℝ (Fin d)) = cubeMap N k 0 := by
    ext i; rw [cubeMap_apply]; simp
  rw [this]
  have := closedCube_subset_closedBall d (cubeMap_mem_closedCube hN k (u := 0) fun i => by simp)
  simpa using this

theorem chaosMass_congr_diag {E : Type*} [MeasurableSpace E] (ν : Measure E) {C C' : E → E → ℝ}
    (h : ∀ t, C t t = C' t t) (x : E → ℝ) : chaosMass ν C x = chaosMass ν C' x := by
  unfold chaosMass chaosMassAt IsCGField.wick
  simp only [id, h]

theorem chaosMass_finset_sum_measure {E : Type*} [MeasurableSpace E] {ι : Type*} (F : Finset ι)
    (μ : ι → Measure E) (C : E → E → ℝ) (x : E → ℝ) :
    chaosMass (∑ k ∈ F, μ k) C x = ∑ k ∈ F, chaosMass (μ k) C x := by
  unfold chaosMass chaosMassAt
  exact lintegral_finsetSum_measure F (fun t => ENNReal.ofReal (IsCGField.wick C x (id t))) μ

end Group

section ClassBound

variable {d : ℕ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The parity class `{k : k ≡ p mod 2}`. -/
def parityClass (N : ℕ) (p : Fin d → ℕ) : Finset (Fin d → Fin N) :=
  Finset.univ.filter fun k => ∀ i, (k i : ℕ) % 2 = p i

/-- The Lebesgue measure on the unit cube. -/
noncomputable abbrev cubeVol (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCube d)

/-- **Kahane decoupling of one parity class** (blueprint L1, proof of Thm L1.17; BP Thm 3.23): the Wick masses of the
cubes of one parity class at level `ε` are dominated, in `q`-th moment, by independent copies of the unit-cube mass at
level `Nε`, up to `e^{q(q−1)(β log N + c₀)/2}`. -/
theorem IsLogCorrFamily.lintegral_class_rpow_le (hX : IsLogCorrFamily P X C β) :
    ∃ c₀, 0 ≤ c₀ ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ (N : ℕ) [NeZero N], ∀ ε, 0 < ε → (N : ℝ) * ε ≤ 1 →
      ∀ p : Fin d → ℕ,
      ∫⁻ ω, (∑ k ∈ parityClass N p, chaosMass (cubeVol d) (fun u v => C ε (cubeMap N k u) (cubeMap N k v))
          (fun u => X ε ω (cubeMap N k u))) ^ q ∂P ≤
        ENNReal.ofReal (Real.exp (q * (q - 1) * (β * Real.log N + c₀) / 2)) *
          ∫⁻ ω', (∑ u : Fin d → Fin N, chaosMass (cubeVol d) (C (N * ε)) (X (N * ε) (ω' u))) ^ q
            ∂(Measure.pi fun _ : (Fin d → Fin N) => P) := by
  classical
  obtain ⟨c₁, hc₁, hcov₁⟩ := hX.cov_affMap_le (Real.sqrt d) (Real.sqrt d)
  obtain ⟨c₂, hc₂, hlog₂⟩ := hX.logBound (Real.sqrt d)
  refine ⟨c₁ + c₂, by positivity, fun {q} hq N _ ε hε hNε p => ?_⟩
  have hN : 0 < N := NeZero.pos N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε1 : ε ≤ 1 := le_trans (le_mul_of_one_le_left hε.le hN1) hNε
  have hNε0 : 0 < (N : ℝ) * ε := by positivity
  set F := parityClass (d := d) N p
  set E := (Fin d → ℕ) × EuclideanSpace ℝ (Fin d)
  -- the two fields on `E`
  have hfX : Continuous fun s : E => cubeMapNat N s.1 s.2 := continuous_cubeMapNat_uncurry N
  have hXp := (hX.field ε hε hε1).comp hfX.measurable
  have hgY : Measurable fun s : E => (modIdx N s.1, s.2) :=
    ((measurable_of_countable (modIdx (d := d) N)).comp measurable_fst).prodMk measurable_snd
  have hYp := ((hX.field (N * ε) hNε0 hNε).pi (ι := Fin d → Fin N)).comp hgY
  have hCX : Continuous (Function.uncurry fun s t : E => C ε (cubeMapNat N s.1 s.2) (cubeMapNat N t.1 t.2)) :=
    (hX.cont ε hε hε1).comp (hfX.prodMap hfX)
  have hCY : Continuous (Function.uncurry fun s t : E => if (modIdx N s.1, s.2).1 = (modIdx N t.1, t.2).1 then
      C (N * ε) (modIdx N s.1, s.2).2 (modIdx N t.1, t.2).2 else 0) := by
    have h1 : Continuous fun z : ((Fin d → ℕ) × (Fin d → ℕ)) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        if modIdx N z.1.1 = modIdx N z.1.2 then C (N * ε) z.2.1 z.2.2 else 0 := by
      refine continuous_prod_of_discrete_left.2 fun a => ?_
      by_cases ha : modIdx N a.1 = modIdx N a.2
      · simp only [ha, ↓reduceIte]; exact hX.cont _ hNε0 hNε
      · simp only [ha, ↓reduceIte]; exact continuous_const
    exact h1.comp (Homeomorph.prodProdProdComm _ _ _ _).continuous
  -- the reference measure and its support
  set ν : Measure E := ∑ k ∈ F, (cubeVol d).map (Prod.mk (natVec k))
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun k _ => measure_lt_top _ _⟩
  set K : Set E := (natVec '' (F : Set (Fin d → Fin N))) ×ˢ closedCube d
  have hK : IsCompact K := ((F.finite_toSet.image natVec).isCompact).prod (isCompact_closedCube d)
  have hνK : ν Kᶜ = 0 := by
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Measure.map_apply measurable_prodMk_left (hK.isClosed.measurableSet.compl)]
    have : Prod.mk (natVec k) ⁻¹' Kᶜ = (closedCube d)ᶜ := by
      ext u; simp only [K, mem_preimage, mem_compl_iff, mem_prod, mem_image, Finset.mem_coe, not_and]
      exact ⟨fun h hu => h ⟨k, hk, rfl⟩ hu, fun h _ => h⟩
    rw [this]; exact restrict_unitCube_compl_closedCube d
  -- the covariance comparison on `K × K`
  have hcomp : ∀ s ∈ K, ∀ t ∈ K, C ε (cubeMapNat N s.1 s.2) (cubeMapNat N t.1 t.2) ≤
      (if (modIdx N s.1, s.2).1 = (modIdx N t.1, t.2).1 then C (N * ε) (modIdx N s.1, s.2).2
        (modIdx N t.1, t.2).2 else 0) + ((⟨β * Real.log N + (c₁ + c₂),
          add_nonneg (mul_nonneg hX.nonneg (Real.log_nonneg hN1)) (by positivity)⟩ : ℝ≥0) : ℝ) := by
    rintro ⟨κ, u⟩ ⟨⟨k, hk, rfl⟩, hu⟩ ⟨κ', u'⟩ ⟨⟨k', hk', rfl⟩, hu'⟩
    simp only [NNReal.coe_mk, modIdx_natVec]
    have hβlog : 0 ≤ β * Real.log N := mul_nonneg hX.nonneg (Real.log_nonneg hN1)
    by_cases hkk : k = k'
    · subst hkk
      rw [if_pos rfl]
      have hεr : ε ≤ (N : ℝ)⁻¹ := by rw [← one_div, le_div_iff₀ hN', mul_comm]; exact hNε
      have h := hcov₁ _ (norm_cubeCorner_le hN k) (N : ℝ)⁻¹ (by positivity) (inv_le_one_of_one_le₀ hN1) ε hε hεr
        u u' (by simpa using closedCube_subset_closedBall d hu) (by simpa using closedCube_subset_closedBall d hu')
      have e1 : ε / (N : ℝ)⁻¹ = N * ε := by rw [div_inv_eq_mul, mul_comm]
      have e2 : Real.log (1 / (N : ℝ)⁻¹) = Real.log N := by rw [one_div, inv_inv]
      rw [e1, e2] at h
      exact le_trans h (by linarith)
    · rw [if_neg hkk, zero_add]
      have hpar : ∀ i, (k i : ℕ) % 2 = (k' i : ℕ) % 2 := fun i => by
        rw [(Finset.mem_filter.1 hk).2 i, (Finset.mem_filter.1 hk').2 i]
      have hsep := inv_le_norm_cubeMap_sub hN hkk hpar hu hu'
      have hx := closedCube_subset_closedBall d (cubeMap_mem_closedCube hN k hu)
      have hy := closedCube_subset_closedBall d (cubeMap_mem_closedCube hN k' hu')
      have hl := abs_le.1 (hlog₂ ε hε hε1 (cubeMap N k u) (cubeMap N k' u') (by simpa using hx) (by simpa using hy))
      have hmax : Real.log (1 / max ε ‖cubeMap N k u - cubeMap N k' u'‖) ≤ Real.log N := by
        have hpos : 0 < max ε ‖cubeMap N k u - cubeMap N k' u'‖ := lt_max_of_lt_left hε
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hpos]
        calc (1 : ℝ) = N * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN'.ne').symm
          _ ≤ N * max ε ‖cubeMap N k u - cubeMap N k' u'‖ :=
            mul_le_mul_of_nonneg_left (hsep.trans (le_max_right _ _)) hN'.le
      have := mul_le_mul_of_nonneg_left hmax hX.nonneg
      show C ε (cubeMap N k u) (cubeMap N k' u') ≤ _
      linarith
  have hKah := lintegral_chaosMass_rpow_le hq hK hνK hXp hYp hCX hCY _ hcomp
  -- the two sides
  have hL : ∀ ω, chaosMass ν (fun s t : E => C ε (cubeMapNat N s.1 s.2) (cubeMapNat N t.1 t.2))
      (fun t => X ε ω (cubeMapNat N t.1 t.2)) = ∑ k ∈ F, chaosMass (cubeVol d)
        (fun u v => C ε (cubeMap N k u) (cubeMap N k v)) (fun u => X ε ω (cubeMap N k u)) := fun ω => by
    rw [chaosMass_finset_sum_measure]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chaosMass_map measurable_prodMk_left hXp]
    rfl
  have hR : ∀ ω' : (Fin d → Fin N) → Ω, chaosMass ν
      (fun s t : E => if (modIdx N s.1, s.2).1 = (modIdx N t.1, t.2).1 then
        C (N * ε) (modIdx N s.1, s.2).2 (modIdx N t.1, t.2).2 else 0)
      (fun t => X (N * ε) (ω' (modIdx N t.1, t.2).1) (modIdx N t.1, t.2).2) ≤
        ∑ u : Fin d → Fin N, chaosMass (cubeVol d) (C (N * ε)) (X (N * ε) (ω' u)) := fun ω' => by
    rw [chaosMass_finset_sum_measure]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      (Finset.sum_le_sum_of_subset (Finset.subset_univ F))
    rw [chaosMass_map measurable_prodMk_left hYp]
    simp only [modIdx_natVec]
    exact chaosMass_congr_diag _ (fun t => by simp) _
  have hq0 : 0 ≤ q := by linarith
  calc ∫⁻ ω, (∑ k ∈ F, chaosMass (cubeVol d) (fun u v => C ε (cubeMap N k u) (cubeMap N k v))
          (fun u => X ε ω (cubeMap N k u))) ^ q ∂P
      = ∫⁻ ω, chaosMass ν (fun s t : E => C ε (cubeMapNat N s.1 s.2) (cubeMapNat N t.1 t.2))
          (fun t => X ε ω (cubeMapNat N t.1 t.2)) ^ q ∂P := lintegral_congr fun ω => by rw [hL]
    _ ≤ _ := hKah
    _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono fun ω' => ENNReal.rpow_le_rpow (hR ω') hq0) zero_le

end ClassBound

section Recursion

variable {d : ℕ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The parity of a piece. -/
def parityOf {N : ℕ} (k : Fin d → Fin N) : Fin d → Fin 2 := fun i => ⟨(k i : ℕ) % 2, Nat.mod_lt _ two_pos⟩

theorem parityClass_eq_filter (N : ℕ) (p : Fin d → Fin 2) :
    parityClass N (fun i => (p i : ℕ)) = Finset.univ.filter fun k : Fin d → Fin N => parityOf k = p := by
  ext k
  simp only [parityClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; funext i; exact Fin.ext (h i)
  · intro h i; rw [← h]; rfl

/-- **Decomposition into parity classes** (blueprint L1, proof of Thm L1.17). -/
theorem chaosMass_unitCube_eq_sum_class {Xε : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {Cε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hXε : IsCGField P Xε Cε) (N : ℕ) [NeZero N]
    (ω : Ω) :
    chaosMass (cubeVol d) Cε (Xε ω) = ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) *
      ∑ p : Fin d → Fin 2, ∑ k ∈ parityClass N (fun i => (p i : ℕ)),
        chaosMass (cubeVol d) (fun u v => Cε (cubeMap N k u) (cubeMap N k v)) (fun u => Xε ω (cubeMap N k u)) := by
  have hg : Measurable fun x => ENNReal.ofReal (wick Cε (Xε ω) x) :=
    ENNReal.measurable_ofReal.comp ((hXε.measurable_wick_uncurry measurable_id).comp
      (measurable_const.prodMk measurable_id))
  unfold chaosMass chaosMassAt
  simp only [id]
  rw [setLIntegral_unitCube_eq_sum (NeZero.pos N) hg, ← Finset.mul_sum]
  congr 1
  simp_rw [parityClass_eq_filter]
  rw [Finset.sum_fiberwise]
  rfl

/-- The crude bound (blueprint L1, (eq:L1crude)): `E M_ε([0,1)^d)^q ≤ |S|^q e^{(q²−q)(β log(1/ε) + c)/2}`. -/
theorem IsLogCorrFamily.lintegral_chaosMass_unitCube_rpow_le_crude (hX : IsLogCorrFamily P X C β) :
    ∃ c, 0 ≤ c ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ ω, chaosMass (cubeVol d) (C ε) (X ε ω) ^ q ∂P ≤
        cubeVol d univ ^ q * ENNReal.ofReal (Real.exp ((q ^ 2 - q) * (β * Real.log (1 / ε) + c) / 2)) := by
  obtain ⟨c, hc, hlog⟩ := hX.logBound (Real.sqrt d)
  refine ⟨c, hc, fun {q} hq ε hε hε1 => ?_⟩
  refine (hX.field ε hε hε1).lintegral_chaosMassAt_rpow_le (ν := cubeVol d) measurable_id ?_ hq
  refine (ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht => ?_
  have ht' : ‖t‖ ≤ Real.sqrt d := by
    simpa using closedCube_subset_closedBall d (unitCube_subset_closedCube d ht)
  have h := (abs_le.1 (hlog ε hε hε1 t t ht' ht')).2
  simp only [sub_self, norm_zero, max_eq_left hε.le, id] at h ⊢
  linarith


/-- The `q`-th moment bound for one level of the recursion, in `[0, ∞]`. -/
theorem IsLogCorrFamily.lintegral_chaosMass_unitCube_rpow_le_step (hX : IsLogCorrFamily P X C β) :
    ∃ c₀, 0 ≤ c₀ ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ (N : ℕ) [NeZero N], ∀ ε, 0 < ε → (N : ℝ) * ε ≤ 1 →
      ∫⁻ ω, chaosMass (cubeVol d) (C ε) (X ε ω) ^ q ∂P ≤
        ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) ^ q * (2 ^ d : ℝ≥0∞) ^ q *
          ENNReal.ofReal (Real.exp (q * (q - 1) * (β * Real.log N + c₀) / 2)) *
          ∫⁻ ω', (∑ u : Fin d → Fin N, chaosMass (cubeVol d) (C (N * ε)) (X (N * ε) (ω' u))) ^ q
            ∂(Measure.pi fun _ : (Fin d → Fin N) => P) := by
  obtain ⟨c₀, hc₀, hcl⟩ := hX.lintegral_class_rpow_le
  refine ⟨c₀, hc₀, fun {q} hq N _ ε hε hNε => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hε1 : ε ≤ 1 := le_trans (le_mul_of_one_le_left hε.le hN1) hNε
  have hq0 : 0 ≤ q := by linarith
  set R := ∫⁻ ω', (∑ u : Fin d → Fin N, chaosMass (cubeVol d) (C (N * ε)) (X (N * ε) (ω' u))) ^ q
    ∂(Measure.pi fun _ : (Fin d → Fin N) => P)
  set e := ENNReal.ofReal (Real.exp (q * (q - 1) * (β * Real.log N + c₀) / 2))
  set T : (Fin d → Fin 2) → Ω → ℝ≥0∞ := fun p ω => ∑ k ∈ parityClass N (fun i => (p i : ℕ)),
    chaosMass (cubeVol d) (fun u v => C ε (cubeMap N k u) (cubeMap N k v)) (fun u => X ε ω (cubeMap N k u))
  have hcard : ((Finset.univ : Finset (Fin d → Fin 2)).card : ℝ≥0∞) = 2 ^ d := by simp
  calc ∫⁻ ω, chaosMass (cubeVol d) (C ε) (X ε ω) ^ q ∂P
      = ∫⁻ ω, (ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) * ∑ p, T p ω) ^ q ∂P := lintegral_congr fun ω => by
        rw [chaosMass_unitCube_eq_sum_class (hX.field ε hε hε1) N ω]
    _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) ^ q * ∫⁻ ω, (∑ p, T p ω) ^ q ∂P := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) ^ q * ∫⁻ ω, (2 ^ d : ℝ≥0∞) ^ (q - 1) * ∑ p, T p ω ^ q ∂P := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun ω => ?_) zero_le
        have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d → Fin 2)) (fun p => T p ω) hq
        rwa [hcard] at this
    _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) ^ q * ((2 ^ d : ℝ≥0∞) ^ (q - 1) * ∑ p, ∫⁻ ω, T p ω ^ q ∂P) := by
        congr 1
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_finset_sum']
        intro p _
        refine (Measurable.pow_const (Finset.measurable_sum _ fun k _ => ?_) q).aemeasurable
        exact ((hX.field ε hε hε1).comp (measurable_affMap _ _)).measurable_chaosMassAt measurable_id
    _ ≤ ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) ^ q * ((2 ^ d : ℝ≥0∞) ^ (q - 1) * ∑ _p : Fin d → Fin 2, e * R) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) zero_le)
          zero_le
        exact hcl hq N ε hε hNε (fun i => (p i : ℕ))
    _ = _ := by
        have h2 : (2 ^ d : ℝ≥0∞) ^ (q - 1) * 2 ^ d = (2 ^ d : ℝ≥0∞) ^ q := by
          calc (2 ^ d : ℝ≥0∞) ^ (q - 1) * 2 ^ d = (2 ^ d : ℝ≥0∞) ^ (q - 1) * (2 ^ d : ℝ≥0∞) ^ (1 : ℝ) := by
                rw [ENNReal.rpow_one]
            _ = (2 ^ d : ℝ≥0∞) ^ ((q - 1) + 1) := (ENNReal.rpow_add _ _ (by simp) (by simp)).symm
            _ = (2 ^ d : ℝ≥0∞) ^ q := by rw [sub_add_cancel]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc ((2 ^ d : ℝ≥0∞) ^ (q - 1)), h2]
        ring


theorem exists_nat_exp_neg_log_le {η K₀ : ℝ} (hη : 0 < η) (hK₀ : 0 < K₀) :
    ∃ N : ℕ, 2 ≤ N ∧ K₀ * Real.exp (-η * Real.log N) ≤ 1 / 2 := by
  have h : Tendsto (fun n : ℕ => K₀ * Real.exp (-η * Real.log n)) atTop (𝓝 (K₀ * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
  rw [mul_zero] at h
  obtain ⟨N, hN1, hN2⟩ := ((h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 2)).exists
  exact ⟨N, hN2, hN1⟩

/-- `(N⁻¹^d)^q · N^d · e^{q(q−1)β log N/2} = e^{−η log N}`, `η = (q−1)(d − βq/2)`. -/
theorem inv_pow_rpow_mul_exp {N : ℕ} (hN : 0 < N) (q β : ℝ) :
    ((N : ℝ)⁻¹ ^ d) ^ q * (N : ℝ) ^ d * Real.exp (q * (q - 1) * (β * Real.log N) / 2) =
      Real.exp (-((q - 1) * (d - β * q / 2)) * Real.log N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e2 : (N : ℝ) ^ d = Real.exp (d * Real.log N) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN', mul_comm]
  have e1 : (N : ℝ)⁻¹ ^ d = Real.exp (-(d * Real.log N)) := by
    rw [inv_pow, e2, Real.exp_neg]
  rw [e1, e2, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- **Thm L1.17 for a log-correlated family** (`GMC-3`): for `1 ≤ q` with `βq < 2d`,
`sup_{ε ∈ (0,1]} E M_ε([0,1)^d)^q < ∞`. -/
theorem IsLogCorrFamily.exists_lintegral_chaosMass_unitCube_rpow_le (hX : IsLogCorrFamily P X C β) {q : ℝ}
    (hq : 1 ≤ q) (hqβ : β * q < 2 * d) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∫⁻ ω, chaosMass (cubeVol d) (C ε) (X ε ω) ^ q ∂P ≤ K := by
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hVfin : cubeVol d univ < ⊤ := measure_lt_top _ _
  rcases hq.eq_or_lt with hq1 | hq1
  · subst hq1
    refine ⟨cubeVol d univ, hVfin, fun ε hε hε1 => le_of_eq ?_⟩
    simp only [ENNReal.rpow_one]
    exact (hX.field ε hε hε1).lintegral_chaosMassAt measurable_id
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨c₀, hc₀, hstep⟩ := hX.lintegral_chaosMass_unitCube_rpow_le_step
  obtain ⟨c, hc, hcrude⟩ := hX.lintegral_chaosMass_unitCube_rpow_le_crude
  set a : ℝ → ℝ≥0∞ := fun ε => ∫⁻ ω, chaosMass (cubeVol d) (C ε) (X ε ω) ^ q ∂P with ha
  set VR := (cubeVol d univ).toReal
  have hafin : ∀ ε, 0 < ε → ε ≤ 1 → a ε < ⊤ := fun ε hε hε1 =>
    lt_of_le_of_lt (hcrude hq ε hε hε1) (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0 hVfin.ne)
      ENNReal.ofReal_lt_top)
  -- the choice of `N`
  set η := (q - 1) * (d - β * q / 2)
  have hη : 0 < η := mul_pos (by linarith) (by linarith)
  set K₀ := ((2 : ℝ) ^ d) ^ q * 2 ^ q * Real.exp (q * (q - 1) * c₀ / 2)
  have hK₀ : 0 < K₀ := by positivity
  obtain ⟨N, hN2, hNθ⟩ := exists_nat_exp_neg_log_le hη hK₀
  have hN : 0 < N := by omega
  have : NeZero N := ⟨hN.ne'⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set θ := K₀ * Real.exp (-η * Real.log N)
  set n : ℝ := (N : ℝ) ^ d
  set FN := ((N : ℝ)⁻¹ ^ d) ^ q * ((2 : ℝ) ^ d) ^ q * Real.exp (q * (q - 1) * (β * Real.log N + c₀) / 2)
  have hθ : FN * (2 ^ q * n) = θ := by
    have := inv_pow_rpow_mul_exp (d := d) hN q β
    simp only [θ, K₀, FN, n, η] at this ⊢
    rw [← this]
    have e : Real.exp (q * (q - 1) * (β * Real.log N + c₀) / 2) =
        Real.exp (q * (q - 1) * (β * Real.log N) / 2) * Real.exp (q * (q - 1) * c₀ / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]; ring
  set D := FN * (2 ^ q * (n * VR) * (2 ^ q * (n * VR + 1)) ^ (q - 1))
  have hD0 : 0 ≤ D := by positivity
  have hθ0 : 0 ≤ θ := by positivity
  -- the real recursion
  have key : ∀ ε, 0 < ε → (N : ℝ) * ε ≤ 1 → (a ε).toReal ≤ θ * (a (N * ε)).toReal + D := by
    intro ε hε hNε
    have hNε0 : 0 < (N : ℝ) * ε := by positivity
    set A : Ω → ℝ≥0∞ := fun ω => chaosMass (cubeVol d) (C (N * ε)) (X (N * ε) ω)
    have hAF := hX.field (N * ε) hNε0 hNε
    have hAm : Measurable A := hAF.measurable_chaosMassAt measurable_id
    have hR := lintegral_sum_pi_rpow_le (ι := Fin d → Fin N) hAm (hAF.ae_chaosMassAt_lt_top measurable_id) hq
      (hafin _ hNε0 hNε)
    have hA1 : ∫⁻ ω, A ω ∂P = cubeVol d univ := hAF.lintegral_chaosMassAt measurable_id
    rw [hA1] at hR
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hR
    have hle := (hstep hq N ε hε hNε).trans (mul_le_mul_of_nonneg_left hR zero_le)
    have hconv : ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) ^ q * (2 ^ d : ℝ≥0∞) ^ q *
        ENNReal.ofReal (Real.exp (q * (q - 1) * (β * Real.log N + c₀) / 2)) = ENNReal.ofReal FN := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, show (2 ^ d : ℝ≥0∞) = ENNReal.ofReal (2 ^ d) by simp,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hconv, ← ENNReal.ofReal_mul (by positivity)] at hle
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    have hAa : (∫⁻ ω, A ω ^ q ∂P) = a (N * ε) := rfl
    rw [hAa] at h2
    calc (a ε).toReal ≤ _ := h2
      _ = FN * (2 ^ q * n) * (a (N * ε)).toReal + D := by simp only [D, n]; ring
      _ = θ * (a (N * ε)).toReal + D := by rw [hθ]
  -- the base scales
  set C3 := ((cubeVol d univ) ^ q).toReal * Real.exp ((q ^ 2 - q) * (β * Real.log N + c) / 2)
  have hbase : ∀ ε, (N : ℝ)⁻¹ < ε → ε ≤ 1 → (a ε).toReal ≤ C3 := by
    intro ε hε hε1
    have hε0 : 0 < ε := lt_trans (by positivity) hε
    have hlog : Real.log (1 / ε) ≤ Real.log N := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hε0]; rw [inv_lt_iff_one_lt_mul₀ hN'] at hε; linarith
    have h1 := hcrude hq ε hε0 hε1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 hVfin.ne)
      ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg)
    have hqq : 0 ≤ q ^ 2 - q := by nlinarith
    have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hqq hX.nonneg)
    nlinarith
  set B := max C3 (2 * D)
  have hind : ∀ m : ℕ, ∀ ε, ((N : ℝ)⁻¹) ^ (m + 1) < ε → ε ≤ 1 → (a ε).toReal ≤ B := by
    intro m
    induction m with
    | zero => intro ε hε hε1; exact (hbase ε (by simpa using hε) hε1).trans (le_max_left _ _)
    | succ m ih =>
      intro ε hε hε1
      by_cases hεN : (N : ℝ)⁻¹ < ε
      · exact (hbase ε hεN hε1).trans (le_max_left _ _)
      · push Not at hεN
        have hε0 : 0 < ε := lt_trans (by positivity) hε
        have hNε : (N : ℝ) * ε ≤ 1 := calc (N : ℝ) * ε ≤ N * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hεN hN'.le
          _ = 1 := mul_inv_cancel₀ hN'.ne'
        have hNε' : ((N : ℝ)⁻¹) ^ (m + 1) < N * ε := by
          rw [pow_succ] at hε
          calc ((N : ℝ)⁻¹) ^ (m + 1) = N * (((N : ℝ)⁻¹) ^ (m + 1) * (N : ℝ)⁻¹) := by
                field_simp
            _ < N * ε := mul_lt_mul_of_pos_left hε hN'
        have := key ε hε0 hNε
        have hB : (a (N * ε)).toReal ≤ B := ih (N * ε) hNε' hNε
        have hθB : θ * (a (N * ε)).toReal ≤ 1 / 2 * B := by
          calc θ * (a (N * ε)).toReal ≤ θ * B := mul_le_mul_of_nonneg_left hB hθ0
            _ ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right hNθ (le_trans (by positivity) (le_max_right _ _))
        have hDB : D ≤ 1 / 2 * B := by have := le_max_right C3 (2 * D); linarith
        linarith
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_lt_top, fun ε hε hε1 => ?_⟩
  have hN1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hN2)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hN1
  have hm' : ((N : ℝ)⁻¹) ^ (m + 1) < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hN1.le (Nat.le_succ m)) hm
  show a ε ≤ _
  rw [← ENNReal.ofReal_toReal (hafin ε hε hε1).ne]
  exact ENNReal.ofReal_le_ofReal (hind m ε hm' hε1)

end Recursion

end LBMHigherDim
