import NonposCharge.Proofs.S16InsCha
import NonposCharge.Proofs.S16InsTop
import NonposCharge.Proofs.S16Sha
import NonposCharge.Proofs.S06Mom
import NonposCharge.Proofs.S08CloRat

/-!
# Proposition 16.20 (`prop:insert`): moments for a free charge at the endpoints
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S16Ins

variable {d : ℕ}

/-- The numbers of one level: `θ = ξ(q+𝖻) = 1 + ξ𝖻 - χ`; `L` is the error in Lemma 6.1, `p` the polynomial, `β' = 𝔅_{t-j}`, `β = 𝔅_t`. -/
theorem num_le {ξ b χ θ L c₁ c₂ Cr p β β' j : ℝ} (e : ξ * b + 1 - χ = θ) (hL : ξ * b * L ≤ θ / 16 * j * Real.log 2 + c₂)
    (hp : p ≤ c₁ * (2 : ℝ) ^ (θ / 16 * j)) (hp0 : 0 ≤ p) (hβ : β' ≤ Cr * (2 : ℝ) ^ ((χ + θ / 8) * j) * β) (hβ0 : 0 ≤ β') :
    Real.exp (-(ξ * b * (j * Real.log 2 - L))) * (p * (2 : ℝ) ^ (-j) * β') ≤ β * (Real.exp c₂ * c₁ * Cr * (2 : ℝ) ^ (-(3 / 4 * θ) * j)) := by
  have h1 : Real.exp (-(ξ * b * (j * Real.log 2 - L))) ≤ Real.exp c₂ * (2 : ℝ) ^ ((θ / 16 - ξ * b) * j) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hr := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-j)
  have hc : 0 ≤ c₁ * (2 : ℝ) ^ (θ / 16 * j) := hp0.trans hp
  have h2 : p * (2 : ℝ) ^ (-j) * β' ≤ c₁ * (2 : ℝ) ^ (θ / 16 * j) * (2 : ℝ) ^ (-j) * (Cr * (2 : ℝ) ^ ((χ + θ / 8) * j) * β) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hp hr.le) hβ hβ0 (mul_nonneg hc hr.le)
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq ?_)
  have e2 : (2 : ℝ) ^ (-(3 / 4 * θ) * j) = (2 : ℝ) ^ ((θ / 16 - ξ * b) * j) * (2 : ℝ) ^ (θ / 16 * j) * (2 : ℝ) ^ (-j) * (2 : ℝ) ^ ((χ + θ / 8) * j) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    rw [← e]; ring
  rw [e2]; ring

variable [NeZero d]

/-- The exponent `p' = min{1, (q+𝖻)/(2ξ)}`. -/
def expo (K : NoiseKernel d) (ξ b : ℝ) : ℝ := min 1 ((charge K ξ + b) / (2 * ξ))

/-- Proposition 16.20 on a probability space with mesh points. -/
theorem moment_mesh (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) {b : ℝ} (hb : 0 ≤ b)
    (hqb : 0 < charge K ξ + b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (_ : MeshPoints S ξ) (t : ℝ≥0), ∀ x ∈ G.core, ∀ y ∈ G.core,
      ∫⁻ ω, (ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom x y) ^ expo K ξ b ∂P ≤ ENNReal.ofReal C := by
  set u := expo K ξ b with hud
  have hu : 0 < u := lt_min one_pos (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  set θ := ξ * (charge K ξ + b) with hθd
  have hθ : 0 < θ := mul_pos hξ hqb
  have huθ : u * ξ ^ 2 ≤ θ / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ξ)).trans (le_of_eq ?_)
    rw [hθd]; field_simp
  have hχ : ξ * b + 1 - chi K ξ = θ := by rw [hθd]; unfold chi; ring
  -- the constants of the geometry and the profile
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨RK, hRK⟩ := exists_isKernelRadius K
  obtain ⟨Cb, K₀, _, hCb, hprof⟩ := Clo.exists_profile hd K hξ hq
  set K₁ := |K₀| + 1 with hK₁
  have hK : 0 < K₁ := by positivity
  obtain ⟨_, -, hM⟩ := good_depth_tail hd RK
  obtain ⟨C₁, hC₁, hM⟩ := hM K hRK ξ hξ hq G K₁ P₀ hP₀
  obtain ⟨C₂, -, hcore⟩ := S05Cor.core_moments hd K hξ hq G K₁ hP₀
  set C₀ := max C₁ C₂ with hC₀d
  have hC₀ : 0 < C₀ := hC₁.trans_le (le_max_left _ _)
  obtain ⟨c, D₁, hc, hD₁, htail⟩ := hM C₀ (le_max_left _ _)
  set p : Polynomial ℝ := Polynomial.C (Real.sqrt d) * P₀ with hp
  have hP₀1 : ∀ j : ℕ, 1 ≤ P₀.eval (j : ℝ) := fun j => by
    have := hP₀.le_eval j j.cast_nonneg; have := Sha.one_le_rOne d; linarith
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hp1 : ∀ j : ℕ, 1 ≤ p.eval (j : ℝ) := fun j => by
    rw [hp, Polynomial.eval_mul, Polynomial.eval_C]; exact one_le_mul_of_one_le_of_one_le hsd (hP₀1 j)
  obtain ⟨Ci, hCi, hins⟩ := insertion_log_lower hd K p
  obtain ⟨P₁, hP₁0, hsharp⟩ := sharp_chains hd hP₀ hC₀
  obtain ⟨n₁, hn₁⟩ := hsharp K hξ hq G K₁
  have hP₁ : ∀ j : ℕ, 0 ≤ P₁.eval (j : ℝ) := fun j => by
    rw [Polynomial.eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hP₁0 i) (by positivity)
  obtain ⟨n₂, hn₂⟩ := S05Cor.exists_good (K := K) hd hξ G K₁ hP₀ hC₀
  obtain ⟨N, hN⟩ := S05Mta.exists_geo_bound G
  set R : ℝ := max 1 N with hR
  have hcR : G.core ⊆ cbox 0 R := fun x hx i => by
    rw [PiLp.zero_apply, sub_zero]
    exact (hN x (S05Mta.dom_sub_domPlus G (G.core_subset hx)) i).trans (le_max_right _ _)
  obtain ⟨n₄, hn₄⟩ := Sha.exists_poly_le (Polynomial.C (2 * (3 * (R + 1)) ^ d * (2 * C₀) * K₁) * P₀) one_pos one_pos
  set m₀ := n₁ + n₂ + n₄ with hm₀
  obtain ⟨CY, hCY, hY⟩ := hcore C₀ (le_max_right _ _) (S05Cor.cOne K ξ) m₀ u hu
  obtain ⟨l, RT, hl0, hRT, hpath⟩ := core_path G
  obtain ⟨CT, hCT, hT⟩ := top_le hd K hξ hq hK hRT hl0 G C₀ P₀ m₀ hc hD₁ hu
  -- the constants of the chain
  obtain ⟨Cr, hCr, hratio⟩ := Clo.exists_ratio hd K hξ hq (by positivity : 0 < θ / 8)
  obtain ⟨c₁, hc₁, hpol⟩ := exists_poly_bound P₁ (by positivity : 0 < θ / 16)
  obtain ⟨c₂, hc₂, hlog⟩ := exists_log_le (mul_nonneg (mul_nonneg hξ.le hb) hCi.le) (by positivity : 0 < θ / 16)
  obtain ⟨c₀, hc₀, hlow⟩ := Sha.exists_le_profile hd K hξ hq
  set G₀ := Real.exp c₂ * c₁ * Cr with hG₀
  have hG₀0 : 0 < G₀ := by positivity
  set Gc := G₀ * (1 + 1 / c₀) with hGc
  have hGc0 : 0 < Gc := by positivity
  obtain ⟨CS, hCS, hS⟩ := chainBd_moment K p hp1 hξ hθ hGc0 hu huθ
  refine ⟨Cb ^ u * (CS + CS + CY + CT), by positivity, fun {Ω _ P} S X t x hx y hy => ?_⟩
  have hat := S.a_pos hξ t
  set B : ℝ≥0 → ℝ := fun s => Cb * S.a ξ s with hBd
  have hB₀ : IsUpperProfile S ξ univ K₀ B := (hprof S).1
  have hB : IsUpperProfile S ξ univ K₁ B := ⟨hB₀.index, hB₀.pos, hB₀.A_le, fun s hs k hk => (hB₀.sub_le s hs k hk).trans (by
    have := hB₀.pos s hs
    have h1 : K₀ ≤ K₁ := by rw [hK₁]; linarith [le_abs_self K₀]
    gcongr)⟩
  have ht : t ∈ (univ : Set ℝ≥0) := mem_univ t
  have hBt : 0 < B t := hB.pos t ht
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  set F : Ω → ℝ≥0∞ := fun ω => (weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom x y / ENNReal.ofReal (B t)) ^ u with hF
  -- from `𝔅_t` to `a_t`
  have hFa : ∀ ω, (ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom x y) ^ u = ENNReal.ofReal (Cb ^ u) * F ω := fun ω => by
    have h0 : ENNReal.ofReal (S.a ξ t)⁻¹ = ENNReal.ofReal Cb * (ENNReal.ofReal (B t))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hBt, ← ENNReal.ofReal_mul hCb.le]
      congr 1; rw [hBd]; field_simp
    rw [← ENNReal.ofReal_rpow_of_pos hCb, hF, ← ENNReal.mul_rpow_of_nonneg _ _ hu.le, h0, div_eq_mul_inv, mul_assoc, mul_comm (ENNReal.ofReal (B t))⁻¹]
  simp only [hFa]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (p := Cb ^ u) (by positivity)]
  refine mul_le_mul' le_rfl ?_
  have hcov : ∀ z w, 0 ≤ b * S.bandCov 0 t z w := fun z w => mul_nonneg hb (bandCov_nonneg' S t.coe_nonneg z w)
  have hA := S06Mom.measurableSet_depth hd hξ X D t
  have hAc : {ω | X.depth D t ω < ⊤}ᶜ = {ω | X.depth D t ω = ⊤} := by ext ω; simp
  have hins_eq : ∀ ω z, S.insertedB b t x y ω z = S.H 0 t z ω - b * S.bandCov 0 t z x - b * S.bandCov 0 t z y := fun ω z => rfl
  -- Step 4
  have h2 : ∫⁻ ω in {ω | X.depth D t ω < ⊤}ᶜ, F ω ∂P ≤ ENNReal.ofReal CT := by
    rw [hAc]
    refine hT X univ B hB t ht (fun m hm hmt => (htail m₀ X univ B hB t ht m hm hmt).1) _ fun ω => ?_
    refine hpath hξ S t ω _ (S.insertedB b t x y ω).continuous (fun z => ?_) x hx y hy
    have h1 := hcov z x; have h2 := hcov z y
    rw [hins_eq]; linarith
  -- the numbers
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hsub : ∀ j : ℕ, j ≤ ⌊t⌋₊ → B (t - j) ≤ Cr * (2 : ℝ) ^ ((chi K ξ + θ / 8) * (j : ℝ)) * B t := fun j hj => by
    have h1 := (hratio S (t - j) j).1
    have hE0 : 0 < (2 : ℝ) ^ ((chi K ξ + θ / 8) * (j : ℝ)) := Real.rpow_pos_of_pos two_pos _
    rw [tsub_add_cancel_of_le (hcast j hj), le_div_iff₀ (S.a_pos hξ _), NNReal.coe_natCast, neg_mul, Real.rpow_neg two_pos.le] at h1
    set E := (2 : ℝ) ^ ((chi K ξ + θ / 8) * (j : ℝ)) with hE
    calc Cb * S.a ξ (t - j) = Cr * E * Cb * (Cr⁻¹ * E⁻¹ * S.a ξ (t - j)) := by field_simp
      _ ≤ Cr * E * Cb * S.a ξ t := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by simp only [hBd]; ring
  have hnum : ∀ j : ℕ, j ≤ ⌊t⌋₊ → Real.exp (-(ξ * b * (j * Real.log 2 - Ci * Real.log ((j : ℝ) + 2)))) * (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j)) ≤
      B t * (G₀ * (2 : ℝ) ^ (-(3 / 4 * θ) * (j : ℝ))) := fun j hj =>
    num_le hχ (by have := hlog j; rwa [mul_assoc] at this) (hpol j) (hP₁ j) (hsub j hj) (hB.pos _ (mem_univ _)).le
  have hGG : G₀ ≤ Gc := le_mul_of_one_le_right hG₀0.le (le_add_of_nonneg_right (by positivity))
  have hnum1 : ∀ j : ℕ, j ≤ ⌊t⌋₊ → Real.exp (-(ξ * b * (j * Real.log 2 - Ci * Real.log ((j : ℝ) + 2)))) * (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j)) ≤
      B t * (Gc * (2 : ℝ) ^ (-(3 / 4 * θ) * (j : ℝ))) := fun j hj => (hnum j hj).trans (by gcongr)
  have hnum2 : Real.exp (-(ξ * b * (⌊t⌋₊ * Real.log 2 - Ci * Real.log ((⌊t⌋₊ : ℝ) + 2)))) * (P₁.eval (⌊t⌋₊ : ℝ) * (2 : ℝ) ^ (-(⌊t⌋₊ : ℝ))) ≤
      B t * (Gc * (2 : ℝ) ^ (-(3 / 4 * θ) * (⌊t⌋₊ : ℝ))) := by
    have h1 := hnum ⌊t⌋₊ le_rfl
    have h3 := hlow hB (t - ⌊t⌋₊) (mem_univ _) (by rw [tsub_le_iff_left]; exact (Nat.lt_floor_add_one t).le)
    have h4 := hP₁ ⌊t⌋₊
    set V := Real.exp (-(ξ * b * (⌊t⌋₊ * Real.log 2 - Ci * Real.log ((⌊t⌋₊ : ℝ) + 2)))) * (P₁.eval (⌊t⌋₊ : ℝ) * (2 : ℝ) ^ (-(⌊t⌋₊ : ℝ))) with hV
    have hV0 : 0 ≤ V := by positivity
    set T := (2 : ℝ) ^ (-(3 / 4 * θ) * (⌊t⌋₊ : ℝ)) with hTd
    have hT0 : 0 < T := Real.rpow_pos_of_pos two_pos _
    calc V = 1 / c₀ * (V * c₀) := by field_simp
      _ ≤ 1 / c₀ * (V * B (t - ⌊t⌋₊)) := by gcongr
      _ ≤ 1 / c₀ * (B t * (G₀ * T)) := by
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h1) (by positivity)
          rw [hV]; ring
      _ ≤ (1 + 1 / c₀) * (B t * (G₀ * T)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [hGc]; ring
  have hball : ∀ (w : Space d) (j : ℕ), cbox w (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ Metric.closedBall w (rd p j) := fun w j z hz => by
    rw [mem_closedBall_iff_norm]
    refine (norm_le_of_mem_cbox_S04Aco hz).trans_eq ?_
    rw [rd, hp, Polynomial.eval_mul, Polynomial.eval_C]; ring
  -- Steps 1 to 3
  have hpt : ∀ᵐ ω ∂P, X.depth D t ω < ⊤ → F ω ≤
      (chainBd S p ξ Gc (3 / 4 * θ) u ⌊t⌋₊ t x ω + chainBd S p ξ Gc (3 / 4 * θ) u ⌊t⌋₊ t y ω) + ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω ^ u) := by
    filter_upwards [hn₁ m₀ (by omega) X univ B hB t ht, hn₂ m₀ (by omega) X univ B hB t ht, ae_band_split hd S t] with ω hch hgood hsplit hdep
    obtain ⟨m, hm, hm0, hmt⟩ := X.depth_mem D t ω hdep
    have hmT : m ≤ ⌊t⌋₊ := Nat.le_floor hmt
    have hmm : m₀ ≤ m := hm0
    have hcomp := (hP₀.component (X.labels D t ω) m G.isBounded_dom hmT (goodLevel_of_depth_le X D t ω hm.le hmt).2.1).2
    choose v₀ hv₀ using hcomp
    obtain ⟨v, -, hg⟩ := hgood m hm.le hmT v₀ fun x _ => hv₀ x
    have hfc := (S.insertedB b t x y ω).continuous
    have hend : ∀ w ∈ G.core, (∀ z, S.insertedB b t x y ω z ≤ S.H 0 t z ω - b * S.bandCov 0 t z w) →
        weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom (X.pt t m (v m w) ω) w ≤
          ENNReal.ofReal (chainS S p ξ Gc (3 / 4 * θ) m ⌊t⌋₊ t w ω * B t) := fun w hw hfw => by
      obtain ⟨Q, q, k1, k2, k3⟩ := hch w hw m hm.le hmt _ (hg.near m le_rfl hmT w)
      rw [← k1]
      refine end_le hξ S hmT hsplit (fun j => zero_le_one.trans (hP₀1 j)) (hball w) k2 k3 hfc hb hfw (L := fun j => Ci * Real.log ((j : ℝ) + 2))
        (fun j hj z hz => hins S j t (hcast j hj) z w ?_) hGc0.le hBt.le hnum1 hnum2
      exact mem_closedBall_iff_norm.1 (hball w j hz)
    have hE1 := hend x hx fun z => by have := hcov z y; rw [hins_eq]; linarith
    have hE2 := hend y hy fun z => by have := hcov z x; rw [hins_eq]; linarith
    have hE3 : weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom (X.pt t m (v m x) ω) (X.pt t m (v m y) ω) ≤
        ENNReal.ofReal (X.coreY D (S05Cor.cOne K ξ) t ω * B t) :=
      (weightedDistanceIn_mono hξ.le (fun z => by
        have h1 := hcov z x; have h2 := hcov z y; rw [hins_eq, Setup.sharp_apply]; linarith) _ _ _).trans
        (S06Mom.core_le hg hmT hm hx hy (le_max_left _ _) hcR hBt (hB.sub_le t ht m hmt) (by simpa using hn₄ m (by omega)))
    rw [weightedDistanceIn_comm ξ hfc] at hE1
    have hY0 : 0 ≤ X.coreY D (S05Cor.cOne K ξ) t ω := by unfold MeshPoints.coreY; positivity
    have hs0 : ∀ w, 0 ≤ chainS S p ξ Gc (3 / 4 * θ) m ⌊t⌋₊ t w ω := fun w => by unfold chainS; positivity
    exact (S06Mom.three_le hfc subset_rfl hBt (hs0 x) (hs0 y) hY0 hu hu1 hE1 hE3 hE2).trans
      (add_le_add (add_le_add (le_chainBd S p hGc0.le hu hu1 m _ t x ω) (le_chainBd S p hGc0.le hu hu1 m _ t y ω)) le_rfl)
  have h1 : ∫⁻ ω in {ω | X.depth D t ω < ⊤}, F ω ∂P ≤ ENNReal.ofReal CS + ENNReal.ofReal CS + ENNReal.ofReal CY := by
    refine (lintegral_mono_ae ((ae_restrict_iff' hA).2 hpt)).trans ?_
    rw [lintegral_add_left' (f := fun ω => chainBd S p ξ Gc (3 / 4 * θ) u ⌊t⌋₊ t x ω + chainBd S p ξ Gc (3 / 4 * θ) u ⌊t⌋₊ t y ω)
      ((hS S t x).1.add (hS S t y).1).restrict, lintegral_add_left' (hS S t x).1.restrict]
    exact add_le_add (add_le_add ((setLIntegral_le_lintegral _ _).trans (hS S t x).2) ((setLIntegral_le_lintegral _ _).trans (hS S t y).2)) (hY X univ B hB t ht)
  rw [← lintegral_add_compl F hA, ENNReal.ofReal_add (by positivity) hCT.le, ENNReal.ofReal_add (by positivity) hCY.le, ENNReal.ofReal_add hCS.le hCS.le]
  exact add_le_add h1 h2

/-- `H_t^{x,y;𝖻}` after an extension of the probability space. -/
theorem insertedB_pull {K : NoiseKernel d} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P)
    {S' : Setup K P'} {e : Ω' → Ω} (h : ∀ s t x p, S'.H s t x p = S.H s t x (e p)) (b : ℝ) (t : ℝ≥0) (x y : Space d) (p : Ω') :
    S'.insertedB b t x y p = S.insertedB b t x y (e p) := by
  ext z
  change S'.H 0 t z p - b * S'.bandCov 0 t z x - b * S'.bandCov 0 t z y = S.H 0 t z (e p) - b * S.bandCov 0 t z x - b * S.bandCov 0 t z y
  rw [h, S'.bandCov_eq_integral t.coe_nonneg, S'.bandCov_eq_integral t.coe_nonneg, S.bandCov_eq_integral t.coe_nonneg, S.bandCov_eq_integral t.coe_nonneg]

theorem measurable_dist (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (G : Geometry d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) (b : ℝ) (t : ℝ≥0) {x y : Space d} (hx : x ∈ G.dom) (hy : y ∈ G.dom) :
    Measurable fun ω => weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom x y := by
  have h := (measurable_dist_sub hd hξ (Or.inl G.isOpen_dom : OpenOrConvex G.dom)
    (((S.continuous_bandCov_left t.coe_nonneg x).const_mul b).add ((S.continuous_bandCov_left t.coe_nonneg y).const_mul b)) hx hy).comp (S.measurable_bandC 0 t)
  convert h using 2 with ω
  simp only [Function.comp_apply]
  congr 1
  funext z
  change S.H 0 t z ω - b * S.bandCov 0 t z x - b * S.bandCov 0 t z y = _
  simp only [S.bandC_apply t.coe_nonneg, Pi.add_apply]; ring

end S16Ins

/-- **Proposition 16.20** (`prop:insert`). -/
theorem inserted_moments {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) {b : ℝ} (hb : 0 ≤ b)
    (hqb : 0 < charge K ξ + b) :
    ∃ p' ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0), ∀ x ∈ G.core, ∀ y ∈ G.core,
      ∫⁻ ω, (ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom x y) ^ p' ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := S16Ins.moment_mesh hd K hξ hq G hb hqb
  refine ⟨S16Ins.expo K ξ b, ⟨lt_min one_pos (by positivity), min_le_left _ _⟩, C, hC, fun {Ω _ P} S t x hx y hy => ?_⟩
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, -⟩ := S06Tam.exists_mesh S ξ
  have h1 := h (S06Tam.pull S he) X t x hx y hy
  simp only [S16Ins.insertedB_pull S (S' := S06Tam.pull S he) (e := e) fun _ _ _ _ => rfl, (S06Tam.pull S he).a_eq S] at h1
  rwa [he.lintegral_comp (((S16Ins.measurable_dist hd hξ G S b t (G.core_subset hx) (G.core_subset hy)).const_mul _).pow_const _)] at h1

end NonposCharge.Proofs
