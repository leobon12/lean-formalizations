import AlmostSureLFPP.PrtRec
import AlmostSureLFPP.SkelC6

/-!
# Step C10a: partners of the geodesics with every factor `1+u` give convergence in probability

* `ManyPkg`: `Skel.StMANY` for the tests `pkg Λ` only.
* `core`: the theorem, with `S_∞` for `D` as a hypothesis. A subsequence is chosen such that at the stage `k` all exceptional events have probability `≲ 2^{-k}` and the errors are `≤ 2^{-k}/1000`; Borel-Cantelli; then `lower` and `recover`.
C10a itself, at the charge, is in `PrtCh.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (cbox_le)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Prt
variable {d : ℕ}

/-- `StMANY` for the tests `pkg Λ` and the pairs `(ψ,q)` with `Q ψ q`: at every point of the mesh all but a fraction `δ` of the levels in `J` have the package. -/
def ManyPkg (d : ℕ) [NeZero d] (Q : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (δ cs A : ℝ), 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ b : ℝ, ∀ Λ : ℝ, 1 ≤ Λ → ∃ v₀ C : ℝ, 1 ≤ v₀ ∧ 0 < C ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), Q ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ (v R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ v - j ∧ W.Pkg o ψ a D Λ p₀ (v - j)) → cs * m ≤ J.card →
    P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))

theorem manyPkg_of [NeZero d] (h : StMANY d) : ManyPkg d fun _ _ => True := by
  intro hd k δ cs A hδ hcs
  obtain ⟨p₀, hp₀, h⟩ := h hd k δ cs A hδ hcs
  refine ⟨p₀, hp₀, fun ψ hψ => ?_⟩
  obtain ⟨B, b, -, -, h⟩ := h ψ hψ
  refine ⟨b, fun Λ hΛ => ?_⟩
  obtain ⟨v₀, C, hv₀, hC, h⟩ := h (.pkg Λ) hΛ
  exact ⟨v₀, C, hv₀, hC, fun q D _ hD => h q D hD⟩

/-! ### Deterministic reductions -/

theorem GeoPart.mono' {F G : ExtMetric (Space d)} {R M M' C C' δ δ' : ℝ} (h : GeoPart F G R M C δ) (hM : M' ≤ M) (hC : C ≤ C') (hδ : δ ≤ δ') : GeoPart F G R M' C' δ' := fun P a b hP hR hl =>
  (h P a b hP hR (hl.trans (ENNReal.ofReal_le_ofReal hM))).mono hδ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

/-- the even levels in `[k/2, k]` -/
def evens (k : ℕ) : Finset ℕ := (Finset.range (k + 1)).filter fun j => k ≤ 2 * j ∧ Even j

theorem mem_evens {k j : ℕ} : j ∈ evens k ↔ j ≤ k ∧ k ≤ 2 * j ∧ Even j := by
  rw [evens, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem card_evens {k : ℕ} (hk : 2 ≤ k) : 1 / 8 * (k : ℝ) ≤ (evens k).card := by
  have h : (Finset.Icc ((k + 3) / 4) (k / 2)).image (fun i => 2 * i) ⊆ evens k := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Icc] at hi
    exact mem_evens.2 ⟨by omega, by omega, even_two_mul i⟩
  have h1 := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ fun a b hab => by simpa using hab, Nat.card_Icc] at h1
  have h2 : k ≤ 8 * (evens k).card := by omega
  have h3 : (k : ℝ) ≤ 8 * (evens k).card := by exact_mod_cast h2
  linarith

/-- the test `pkg` at `(z, 2^{-j})` contains contact for `T` in `A_{2^{-j}}(z)` -/
theorem contact_of_at {ψ q v Λ : ℝ} {a : Scale → ℝ} {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} (h : (Tst.pkg Λ).At ψ q a v D T z j) : Contact T z (rad j) Λ := by
  obtain ⟨c, h⟩ := h
  have h1 := contact_aff.1 (PkgEv.half_T h).contact
  have e : NonposCharge.Proofs.affE (rad j) z (0 : Space d) = z := by simp [NonposCharge.Proofs.affE_apply]
  rwa [e, mul_one] at h1

theorem shells_of {ψ q v Λ : ℝ} {a : Scale → ℝ} {D T : ExtMetric (Space d)} {k : ℕ} (hk : 2 ≤ k) {R : ℝ}
    (h : ¬ ∃ z ∈ mesh d k ∩ cbox 0 R, 1 / 2 * ((evens k).card : ℝ) < ({j | j ∈ evens k ∧ ¬ (Tst.pkg Λ).At ψ q a v D T z j}.ncard : ℝ)) : Shells T k R Λ := by
  classical
  intro z hz
  push Not at h
  have h1 := h z hz
  have e : {j | j ∈ evens k ∧ ¬ (Tst.pkg Λ).At ψ q a v D T z j} = ((evens k).filter fun j => ¬ (Tst.pkg Λ).At ψ q a v D T z j : Finset ℕ) := by ext j; simp
  rw [e, ncard_coe_finset] at h1
  have h2 : (((evens k).filter fun j => (Tst.pkg Λ).At ψ q a v D T z j).card : ℝ) + ((evens k).filter fun j => ¬ (Tst.pkg Λ).At ψ q a v D T z j).card = (evens k).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := evens k) fun j => (Tst.pkg Λ).At ψ q a v D T z j
  refine ⟨(evens k).filter fun j => (Tst.pkg Λ).At ψ q a v D T z j, by linarith [card_evens hk], fun j hj => ?_⟩
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
  obtain ⟨h5, h6, h7⟩ := mem_evens.1 h3
  exact ⟨h6, h5, h7, contact_of_at h4⟩

/-- both halves together -/
theorem epi_of_partners {ψ : ℝ} {D : LSCMetric (Space d)} (hl : D.toExtMetric.IsLength) (hc : EucCont D.toExtMetric) (hS : SInf D.toExtMetric) {φ : ℕ → C(Space d, ℝ)} {C : ℝ} (hC : 0 ≤ C) (hSh : ∀ R : ℕ, ∀ᶠ k in atTop, Shells (pathMet ψ (φ k)) k R C)
    (H : ∀ (R : ℕ) (M u : ℝ), 1 ≤ R → 0 < u → ∀ᶠ k in atTop, GeoPart D.toExtMetric (pathMet ψ (φ k)) R M (1 + u) (rad k / 1000) ∧ GeoPart (pathMet ψ (φ k)) D.toExtMetric R M (1 + u) (rad k / 1000)) :
    Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) D := by
  have hJ : StJ1 d := Jon.main_a
  have hreg := Lcz.regular_of_curves D hl hc
  have hδ : Tendsto (fun k => (rad k : ℝ) / 1000) atTop (𝓝 0) := by simpa using tendsto_rad.div_const 1000
  have e : ∀ n p, lfppDist ψ (φ n) p = pathMet ψ (φ n) p := fun n p => (pathMet_apply ψ (φ n) p.1 p.2).symm
  refine Lcz.epi_of (fun z p hz => ?_) fun p c ε hp hε => ?_
  · simp only [e]
    exact lower hJ (fun n => NonposCharge.Proofs.pathMet_isLocallyRegular ψ (φ n)) (fun n => Acv.eucCont_pathMet ψ (φ n)) hc hS hδ (fun R M u hR hu => (H R M u hR hu).mono fun _ h => h.2) hz.fst_nhds hz.snd_nhds
  · simp only [e]
    exact recover hJ hreg hc (fun n => pathMet_isLength ψ (φ n)) (fun n => Acv.eucCont_pathMet ψ (φ n)) hC hSh (fun R M u hR hu => (H R M u hR hu).mono fun _ h => h.1) p c ε hp hε

/-! ### Borel-Cantelli -/

theorem ae_eventually_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℕ → Set Ω} {c : ℝ} {N : ℕ} (h : ∀ k, N ≤ k → P (B k) ≤ ENNReal.ofReal (c * rad k)) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ B k := by
  have hs : Summable fun k => c * (rad k : ℝ) := by
    simp only [rad_eq, one_mul]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have h1 : ∑' k, P (if N ≤ k then B k else ∅) ≠ ∞ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k => ?_)
    split_ifs with hk
    · exact h k hk
    · simp
  filter_upwards [ae_eventually_notMem h1] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with k h2 h3
  rwa [ite_eq_left h3] at h2

/-! ### The theorem -/

theorem core [NeZero d] {Q : ℝ → ℝ → Prop} (hM : ManyPkg d Q) (hd : 2 ≤ d) (k : Option (NoiseKernel d)) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), 0 < ψ → Q ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → (∀ᵐ ω ∂P, SInf (D (W.h ω)).toExtMetric) → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), W.Seq o ψ a D Λ p₀ ρ v →
      (∀ u : ℝ, 0 < u → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → Tendsto (fun n => P (W.badGeo (o n) ψ (a n) D (v n) R M u (δ n))) atTop (𝓝 0)) →
        ConvSeq P ψ (fun n => W.φ (o n) ψ (a n) (v n)) fun ω => D (W.h ω) := by
  obtain ⟨p₀, hp₀, hM⟩ := hM hd k (1 / 2) (1 / 8) 1 (by norm_num) (by norm_num)
  refine ⟨p₀, hp₀, fun ψ q D hψ hQ hD Λ hΛ Ω _ P _ W hW hSI o a ρ v hS H s hs => ?_⟩
  obtain ⟨b, hM⟩ := hM ψ hψ
  obtain ⟨v₀, C, hv₀, hC, hM⟩ := hM Λ hΛ
  have hS' := hS.subseq hs
  have hu0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose δ hδ hbad using fun k : ℕ => H (1 / ((k : ℝ) + 1)) (hu0 k)
  -- the subsequence
  obtain ⟨t, ht, hgood⟩ : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ k, δ k (s (t k)) ≤ rad k / 1000 ∧
      (∀ R ∈ Iic k, 1 ≤ R → P (W.badGeo (o (s (t k))) ψ (a (s (t k))) D (v (s (t k))) R (k + 1) (1 / ((k : ℝ) + 1)) (δ k (s (t k)))) ≤ ENNReal.ofReal (1 * rad k)) ∧ v₀ * vk (ρ (s (t k))) ≤ v (s (t k)) - k := by
    refine extraction_forall_of_eventually' (P := fun k n => δ k (s n) ≤ rad k / 1000 ∧
      (∀ R ∈ Iic k, 1 ≤ R → P (W.badGeo (o (s n)) ψ (a (s n)) D (v (s n)) R (k + 1) (1 / ((k : ℝ) + 1)) (δ k (s n))) ≤ ENNReal.ofReal (1 * rad k)) ∧ v₀ * vk (ρ (s n)) ≤ v (s n) - k) fun k => ?_
    have h0 := rad_pos k
    refine eventually_atTop.1 ((((hδ k).comp hs.tendsto_atTop).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < rad k / 1000))).and (((eventually_all_finite (finite_Iic k)).2 fun R _ => ?_).and ?_))
    · by_cases hR : 1 ≤ R
      · filter_upwards [((hbad k R (k + 1) (by exact_mod_cast hR) (by positivity)).comp hs.tendsto_atTop).eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 * rad k)))] with n hn _
        exact hn
      · exact Eventually.of_forall fun _ h => absurd h hR
    · filter_upwards [hS'.rad.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * v₀))), hS'.top.eventually (eventually_ge_atTop (2 * (k : ℝ) + 1))] with n h1 h2
      have h3 : 0 < v (s n) := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      have h4 : vk (ρ (s n)) ≤ 1 / (2 * v₀) * v (s n) := (div_le_iff₀ h3).1 h1
      have h5 : v₀ * vk (ρ (s n)) ≤ v₀ * (1 / (2 * v₀) * v (s n)) := by gcongr
      have h6 : v₀ * (1 / (2 * v₀) * v (s n)) = v (s n) / 2 := by field_simp
      linarith
  refine ⟨t, ht, ?_⟩
  -- the two exceptional events
  have hA : ∀ᵐ ω ∂P, ∀ R : ℕ, 1 ≤ R → ∀ᶠ k : ℕ in atTop, ω ∉ W.badGeo (o (s (t k))) ψ (a (s (t k))) D (v (s (t k))) R (k + 1) (1 / ((k : ℝ) + 1)) (δ k (s (t k))) := by
    refine ae_all_iff.2 fun R => ?_
    by_cases hR : 1 ≤ R
    · exact (ae_eventually_of (N := R) fun k hk => (hgood k).2.1 R hk hR).mono fun ω h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hR
  have hB : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ k : ℕ in atTop, ω ∉ {ω | ∃ z ∈ mesh d k ∩ cbox 0 ((R : ℝ) + 1), 1 / 2 * ((evens k).card : ℝ) <
      ({j | j ∈ evens k ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q (a (s (t k))) (v (s (t k))) (W.M D ω) (W.T (o (s (t k))) ψ (a (s (t k))) (v (s (t k))) ω) z j}.ncard : ℝ)} := by
    refine ae_all_iff.2 fun R => ae_eventually_of (c := C * ((R : ℝ) + 1) ^ d) (N := 2) fun k hk => ?_
    have hf := hS.fam (s (t k))
    refine (hM q D hQ hD P W hW _ _ hf.adm _ hf.nrm (v (s (t k))) ((R : ℝ) + 1) k (evens k) (by have : (0 : ℝ) ≤ R := R.cast_nonneg; linarith) (fun j hj => ?_) (card_evens hk)).trans (le_of_eq ?_)
    · have h1 := (mem_evens.1 hj).1
      have h2 : (j : ℝ) ≤ k := Nat.cast_le.2 h1
      have h3 := (hgood k).2.2
      have h4 := four_le_vk (ρ (s (t k)))
      have h5 : (0 : ℝ) ≤ j := j.cast_nonneg
      have h6 : v₀ * vk (ρ (s (t k))) ≤ v (s (t k)) - j := by linarith
      exact ⟨h1, h6, hf.pkg _ ⟨by nlinarith, by linarith⟩⟩
    · rw [one_mul]; rfl
  filter_upwards [hA, hB, hSI, ST.ae_isLength hD P W.h W.isNormalizedLGF, Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω h1 h2 h3 h4 h5
  refine epi_of_partners h4 (eucCont_of h5) h3 (C := Λ * Real.exp b) (by positivity) (fun R => ?_) fun R M u hR hu => ?_
  · filter_upwards [h2 R, eventually_ge_atTop 2] with k hk hk2
    exact fun z hz => shells_of hk2 hk z ⟨hz.1, cbox_le hz.2 (by linarith)⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (max M (1 / u))
    filter_upwards [h1 R hR, eventually_ge_atTop N] with k hk hkN
    have h6 : (N : ℝ) ≤ k := Nat.cast_le.2 hkN
    have h7 : M ≤ (k : ℝ) + 1 := by linarith [le_max_left M (1 / u)]
    have h8 : 1 / ((k : ℝ) + 1) ≤ u := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hu).1 ((le_max_right M (1 / u)).trans (hN.trans (h6.trans (by linarith : (k : ℝ) ≤ k + 1))))
      linarith
    have hk' := not_not.1 hk
    exact ⟨GeoPart.mono' hk'.1 h7 (by linarith) (hgood k).1, GeoPart.mono' hk'.2 h7 (by linarith) (hgood k).1⟩

end AlmostSureLFPP.Prt
