import ChargeContinuity.SkelRJoin3
import ChargeContinuity.SkelRNum

/-!
# The derivation of `StR8`: one bin

* `det_count`: at one field `g`, if the chosen geodesic `P` has the supplied sites `𝒩` in this bin, the conclusions of `StR3`, `StR4`, `StR2b` and the choice of the output geodesics give `cnt ≥ ½(w/(2k))^k`.
* `prob_bin`: the probability of such a count, from `StR5`, `StR6`, with the numbers.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

variable {d : ℕ}

open scoped Classical in
theorem det_count {D : ℝ → Distr d → LSCMetric (Space d)} {w₀ : Space d → ℝ} {a b : ℝ} {q : Cnt} {F : Fix} {lam ρ M w : ℝ} {g : Distr d} {Rc : Distr d → Set (Space d)} {X Y : Distr d → Space d} {sel : Distr d → ℝ → Space d} {𝓛 : Finset C(Space d, ℝ)} {m₀ : ℕ}
    {cen 𝒩 : Finset (Space d)} {P : ℝ → Space d} (hq : q.U₀ = F.U₀ ∧ q.g₀ = F.g₀ ∧ q.C₆ = 2 * F.A₀ / lam) (ht : q.t ∈ Icc a b) (hr : 0 < q.r) (hρ : ρ ≤ 1 / 20) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hL : IsList a b lam M 𝓛) (hA : 0 ≤ F.A₀) (ha : 0 ≤ F.a₀)
    (hsh : ∀ z ∈ cen, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (hap : ∀ z ∈ cen, ∀ z' ∈ cen, z ≠ z' → 24 * q.r < ‖z - z'‖) (h𝒩 : 𝒩 ⊆ cen)
    (hP : IsMin (dz D q.t g) w₀ (annA d) P 0 1) (hP0 : P 0 = X g) (hP1 : P 1 = Y g) (cost : wdist (dz D q.t g) w₀ (annA d) (X g) (Y g) ≤ ENNReal.ofReal F.U₀) (hc : Collars (X g) (Y g))
    (hsup : ∀ z ∈ 𝒩, ∃ f ∈ 𝓛, IsSup (dm D q.t g) (dm D q.s g) w₀ F q.v q.bv ρ q.r q.u P 0 1 z f)
    (h3 : IsCnd (dz D q.t g) F q.r q.u P 0 1 𝒩 → 2 * q.k ≤ 𝒩.card ∧ 𝒩.card.choose q.k ≤ 2 * ((𝒩.powersetCard q.k).filter fun 𝒮 => Legal ρ q.r P 0 1 𝒮).card)
    (h4 : ∀ (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)), Legal ρ q.r P 0 1 𝒮 → (∀ z ∈ 𝒮, lab z ∈ 𝓛 ∧ IsSup (dm D q.t g) (dm D q.s g) w₀ F q.v q.bv ρ q.r q.u P 0 1 z (lab z)) → Del D w₀ q.t q.s g F q.v q.bv lam q.r q.u (P 0) (P 1) 𝒮 lab)
    (hcls : Cls D w₀ q.t g lam⁻¹ F.U₀ (Rc g)) (hsel : ∀ Z, IsLbl q.r Z → Z ⊆ cen ×ˢ 𝓛 → SelOk D w₀ q.t X Y sel g (fsum Z q.r))
    (good : GTest (dz D q.t g) (dz D q.s g) w₀ (Rc g) q.c' q.ε (2 * q.U₀)) (left : X g ∈ Rc g) (right : Y g ∈ Rc g)
    (bad : ENNReal.ofReal (q.c' - q.Γ) * wdist (dz D q.t g) w₀ (annA d) (X g) (Y g) ≤ wdist (dz D q.s g) w₀ (annA d) (X g) (Y g))
    (hm₀ : ∀ c : ℕ, F.g₀ * q.k * lam ≤ 2 * F.A₀ * c → m₀ ≤ c) (hk : 1 ≤ q.k) (hu : 0 ≤ q.u) (hw : 0 < w) (hw2 : w ≤ 2 * q.k) (hwN : w ≤ 𝒩.card * q.u) :
    (w / (2 * q.k)) ^ q.k / 2 ≤ cnt cen 𝓛 q.r q.u m₀ q.k fun Z => AZ q D w₀ Rc X Y sel Z g := by
  have hU : wlen (dz D q.t g) w₀ P 0 1 ≤ ENNReal.ofReal F.U₀ := by rw [hP.eq, hP0, hP1]; exact cost
  have hcP : Collars (P 0) (P 1) := by rw [hP0, hP1]; exact hc
  obtain ⟨h5, h6⟩ := h3 (isCnd_of_isSup hA ha hρ hP hcP hU (fun z hz z' hz' => hap z (h𝒩 hz) z' (h𝒩 hz')) fun z hz => (hsup z hz).imp fun f hf => hf.2)
  choose! lab hlab using hsup
  refine cnt_ge hL hsh hap h𝒩 (fun z hz => (hlab z hz).1) hk (by omega) hu hw hw2 hwN (h6.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun 𝒮 h𝒮 => ?_)))
  obtain ⟨h7, h8⟩ := Finset.mem_filter.1 h𝒮
  obtain ⟨h9, h10⟩ := Finset.mem_powersetCard.1 h7
  have h11 := h4 𝒮 lab h8 fun z hz => hlab z (h9 hz)
  rw [hP0, hP1] at h11
  have hin : ∀ Z ⊆ 𝒮, Z.image (lbl lab) ⊆ cen ×ˢ 𝓛 := fun Z hZ p hp => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨h𝒩 (h9 (hZ hz)), (hlab z (h9 (hZ hz))).1⟩
  have hlb : ∀ Z ⊆ 𝒮, IsLbl q.r (Z.image (lbl lab)) := fun Z hZ => isLbl_image hL hsh hap ((hZ.trans h9).trans h𝒩) fun z hz => (hlab z (h9 (hZ hz))).1
  exact Finset.mem_filter.2 ⟨h7, az_of_legal hq h10 ht hr hlam hlam1 hL (hlb 𝒮 Finset.Subset.rfl) (fun z hz => (hlab z (h9 hz)).1) hm₀ h11 hcls hc (fun Z hZ => hsel _ (hlb Z hZ) (hin Z hZ)) good left right (by rw [hq.1]; exact cost) bad⟩

variable [NeZero d]

open scoped Classical in
/-- `E`, `G`: `E = exp(ζ(kM)²/(2(1-ζ)))`, `G = C·M·(U·M)`; `m ≥ m₀` gives `θ m/2 ≥ D₂ + 1`. -/
theorem prob_bin (hd : 2 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {cen : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {r a b lam M U ζ u T C D₂ D₃ θ : ℝ} {k n m₀ : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1 / 240) (hL : IsList a b lam M 𝓛) (hM : 1 ≤ M) (hU : 1 ≤ U) (h0 : 0 < ζ) (h1 : ζ < 1) (hu : 0 ≤ u) (hT : 0 < T) (hC : 1 ≤ C) (hun : u ≤ (2 : ℝ) ^ (-(θ * n))) (hNn : (cen.card : ℝ) ≤ C * (2 : ℝ) ^ (D₃ * n)) (hJ : (𝓛.card : ℝ) ≤ M)
    (hζ : (1 - ζ) * D₃ ≤ θ / 2) (hm₀ : ∀ m : ℕ, m₀ ≤ m → D₂ + 1 ≤ θ / 2 * m) (𝒜 : Finset (Space d × C(Space d, ℝ)) → Distr d → Prop) (hA : ∀ Z, NullMeasurableSet {g | 𝒜 Z g} (μ.map S.h))
    (hout : ∀ᵐ ω ∂μ, ∀ 𝒵 : Finset (Finset (Space d × C(Space d, ℝ))), (∀ Z ∈ 𝒵, Z.card ≤ k ∧ (∀ p ∈ Z, p.1 ∈ cen ∧ ∀ x, p.2 x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1) ∧ 𝒜 Z (addF (S.h ω) (-(fsum Z r)))) → ((𝒵.biUnion fun Z => Z.image Prod.fst).card : ℝ) ≤ U) :
    Off μ (T⁻¹ * ((k + 1) * (Real.exp (ζ * (k * M) ^ 2 / (2 * (1 - ζ))) * (C * M * (U * M)) ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n))))) fun ω => cnt cen 𝓛 r u m₀ k (fun Z => 𝒜 Z (S.h ω)) < T := by
  have := S.isProbabilityMeasure
  have hmeas : Measurable S.h := (ST.isSpherePinnedField_iff.1 (A2.isSpherePinnedField_h hd S)).1.measurable
  have h2 := prob_cnt (cen := cen) (𝓛 := 𝓛) (r := r) (u := u) (T := T) (m₀ := m₀) (k := k) (fun Z ω => 𝒜 Z (S.h ω)) (fun Z => (hA Z).preimage (hmeas.quasiMeasurePreserving μ)) hu hT
  refine (measure_mono fun ω hω => ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le))))
  · exact not_lt.1 hω
  set E := Real.exp (ζ * (k * M) ^ 2 / (2 * (1 - ζ))) with hE
  set G := C * M * (U * M) with hG
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hM) (one_le_mul_of_one_le_of_one_le hU hM)
  have h3 : ∀ m ∈ Finset.Icc m₀ k, u ^ m * ∑ Z ∈ fam cen 𝓛 r m, μ.real {ω | 𝒜 Z (S.h ω)} ≤ E * G ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n)) := fun m hm => by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    have h4 := sum_prob_le hd S hm2 hr hr' hL (by linarith) (by linarith) h0 h1 𝒜 hA hout
    have h5 := term_le (m := m) (n := n) hu (Nat.cast_nonneg cen.card) (Nat.cast_nonneg 𝓛.card) hU h0 h1 hM hC hun hNn hJ hζ hG
    calc u ^ m * ∑ Z ∈ fam cen 𝓛 r m, μ.real {ω | 𝒜 Z (S.h ω)} ≤ u ^ m * (E * (((cen.card * 𝓛.card : ℕ) : ℝ) ^ m) ^ (1 - ζ) * ((U * 𝓛.card) ^ m) ^ ζ) := by gcongr
      _ = E * (u ^ m * ((((cen.card : ℝ) * 𝓛.card) ^ m) ^ (1 - ζ) * ((U * 𝓛.card) ^ m) ^ ζ)) := by push_cast; ring
      _ ≤ E * (G * (2 : ℝ) ^ (-(θ / 2 * n))) ^ m := by gcongr
      _ = E * (G ^ m * (2 : ℝ) ^ (-(θ / 2 * m * n))) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(θ / 2 * n))), ← Real.rpow_mul (by norm_num)]; congr 3; ring
      _ ≤ E * (G ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n))) := by
          gcongr
          · norm_num
          · exact hm₀ m hm1
      _ = _ := by ring
  calc ∑ m ∈ Finset.Icc m₀ k, u ^ m * ∑ Z ∈ fam cen 𝓛 r m, μ.real {ω | 𝒜 Z (S.h ω)} ≤ (Finset.Icc m₀ k).card • (E * G ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n))) := Finset.sum_le_card_nsmul _ _ _ h3
    _ ≤ (k + 1) * (E * G ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n))) := by
        rw [nsmul_eq_mul]
        gcongr
        rw [Nat.card_Icc]
        exact_mod_cast Nat.sub_le _ _

end ChargeContinuity.SkelR
