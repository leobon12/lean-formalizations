import AlmostSureLFPP.ConStep
import AlmostSureLFPP.ConGen
import AlmostSureLFPP.ItrMain
import AlmostSureLFPP.SkelB5
import NonposCharge.Proofs.S09LocPath

/-!
# Step B8, part 4: one contraction step on one band, with probability

`step_prob`: from J4, MANY, B4r, B4j, B5l. Order of the constants: `pM, B, b` (MANY with `δ = 1/4`, `cs = 1/20`, `A = 1`), `A₀` (B5l), `A₁ = 2^{240(A₀+1)}`, `τ = e^{-b}/(4A₁)`, `H` (B4r), `λ = 1/(2H²e^{2b})`, `C` (B4j);
then `e, ζ` are given; `N ≥ 4Ce^b/e`, `η` (B4j), local match with `cap = 4He^b` and accuracy `ζ/(2(1+He^b))`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Con
variable {d : ℕ}

/-! ### Numbers and unions -/

theorem num_ok {X A₀ l m c : ℝ} (hA : 0 < A₀) (hl : 0 < l) (hX : X ≤ m * l) (hc : m ≤ 20 * c) : 3 * (X - -(A₀ * m) * l) ≤ c / 4 * (240 * (A₀ + 1) * l) := by
  have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 3 * (A₀ + 1) * l by positivity)
  linarith

theorem rate_add {a b c m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) : ENNReal.ofReal (a * (2 : ℝ) ^ (-(1 * m))) + ENNReal.ofReal (b * (2 : ℝ) ^ (-(c * m))) ≤ ENNReal.ofReal ((a + b) * (2 : ℝ) ^ (-(min 1 c * m))) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) ha) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hb))
  · exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
  · exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hm)

theorem fin_union {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p r : Ω → Prop} {S : Set Ω} {x y : ℝ≥0∞} (hx : P {ω | ¬ p ω} ≤ x) (hS : P S ≤ y) (h : ∀ ω, ω ∉ S → p ω → r ω) : P {ω | ¬ r ω} ≤ x + y := by
  refine (measure_mono (t := {ω | ¬ p ω} ∪ S) fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hx hS))
  by_contra hcon
  rw [mem_union, not_or] at hcon
  exact hω (h ω hcon.2 (not_not.1 hcon.1))

theorem cnt {J : Finset ℕ} {p r : ℕ → Prop} (h : ∀ j ∈ J, p j → r j) : ({j | j ∈ J ∧ p j}.ncard : ℝ) ≤ ({j | j ∈ J ∧ r j}.ncard : ℝ) :=
  Nat.cast_le.2 (ncard_le_ncard (fun j hj => ⟨hj.1, h j hj.1 hj.2⟩) (J.finite_toSet.subset fun _ hj => hj.1))

/-! ### The test of a level -/

theorem RootOK.mono {F : ExtMetric (Space d)} {H H' τ : ℝ} (h : RootOK F H τ) (h0 : 0 < H) (hH : H ≤ H') : RootOK F H' τ :=
  ⟨fun P a b hP => (ENNReal.ofReal_le_ofReal (inv_anti₀ h0 hH)).trans (h.1 P a b hP), fun P a b A a' b' hP hA => (h.2 P a b A a' b' hP hA).trans (add_le_add (ENNReal.ofReal_le_ofReal hH) le_rfl)⟩

theorem JuncOK.mono {F : ExtMetric (Space d)} {η η' C : ℝ} {N : ℕ} (h : JuncOK F η C N) (hη : η' ≤ η) : JuncOK F η' C N := fun x hx => by
  obtain ⟨w, ρ, h1, h2⟩ := h x hx
  exact ⟨w, ρ, fun i => ⟨le_trans (by linarith) (h1 i).1, (h1 i).2⟩, h2⟩

/-- the test of a level: `root ∧ junc ∧ lm` -/
def tst (H τ η C cap ζ : ℝ) (N : ℕ) : Tst := .and (.root H τ) (.and (.junc η C N) (.lm cap η ζ))

theorem lvl_of_at {ψ q v b H τ η C ζ K : ℝ} {N : ℕ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ}
    (h : ((tst H τ η C (4 * (H * Real.exp b)) ζ N).loose b).At ψ q a v D T z j) :
    (kap ψ q a v j ≤ K → LvlOK D T K (H * Real.exp b) (τ * Real.exp b) η (C * Real.exp b) (2 * ζ) N z j) ∧
      ((kap ψ q a v j)⁻¹ ≤ K → LvlOK T D K (H * Real.exp b) (τ * Real.exp b) η (C * Real.exp b) (2 * ζ) N z j) := by
  obtain ⟨c, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  have e : 4 * (H * Real.exp b) / 2 = 2 * (H * Real.exp b) := by ring
  rw [e] at h5 h6
  have h7 := uT_div_uD (ψ := ψ) (q := q) (v := v) (c := c) ha j
  refine ⟨fun hK => ⟨uD ψ q j c, uT ψ a v j c, ?_, h1, h4, h5⟩, fun hK => ⟨uT ψ a v j c, uD ψ q j c, ?_, h2, h3, h6⟩⟩
  · rw [← h7, div_le_iff₀ (uD ψ q j c).2] at hK
    exact hK
  · rw [← h7, inv_div, div_le_iff₀ (uT ψ a v j c).2] at hK
    exact hK

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem bad_tst (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) {H₀ H τ η₀ η C cap ζ B v p : ℝ} {N : ℕ} (hH : 0 < H₀) (hH' : H₀ ≤ H) (hη : η ≤ η₀) (hp : 0 ≤ p)
    (h1 : P (W.badHyp o ψ a D (.root H₀ τ) 0 v) ≤ ENNReal.ofReal p) (h2 : P (W.badHyp o ψ a D (.junc η₀ C N) 0 v) ≤ ENNReal.ofReal p) (h3 : P (W.badHyp o ψ a D (.lm cap η ζ) B v) ≤ ENNReal.ofReal p) :
    P (W.badHyp o ψ a D (tst H τ η C cap ζ N) B v) ≤ ENNReal.ofReal (3 * p) := by
  have hs : W.badHyp o ψ a D (tst H τ η C cap ζ N) B v ⊆ W.badHyp o ψ a D (.root H₀ τ) 0 v ∪ (W.badHyp o ψ a D (.junc η₀ C N) 0 v ∪ W.badHyp o ψ a D (.lm cap η ζ) B v) := fun ω hω => by
    by_contra hcon
    simp only [mem_union, not_or, World.badHyp, Set.mem_ofPred_eq, not_not] at hcon
    exact hω ⟨⟨RootOK.mono hcon.1.1 hH hH', RootOK.mono hcon.1.2 hH hH'⟩, ⟨JuncOK.mono hcon.2.1.1 hη, JuncOK.mono hcon.2.1.2 hη⟩, hcon.2.2⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add h1 ((measure_union_le _ _).trans (add_le_add h2 h3))).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add hp (by linarith)]
  congr 1; ring

theorem eucCont_T (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (v : ℝ) (ω : Ω) : EucCont (W.T o ψ a v ω) := eucCont_of (NonposCharge.Proofs.pathMet_isLocallyRegular ψ _).continuous_val

end

/-- the constants of one step and the statement of one step, for given `e, ζ, lam` of J5 -/
def StepP (d : ℕ) [NeZero d] (k : Option (NoiseKernel d)) (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ p₀ e ζ lam : ℝ) : Prop :=
  ∃ B cap η ζ₀ p₁ γ v₁ : ℝ, 0 ≤ B ∧ 0 < cap ∧ 0 < η ∧ 0 < ζ₀ ∧ 0 < p₁ ∧ 0 < γ ∧ 1 ≤ v₁ ∧ ∀ R M : ℝ, ∃ (C : ℝ) (m₁ : ℕ), 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v →
      ∀ (lo m : ℕ) (J : Finset ℕ), m₁ ≤ m → 8 ≤ lo → 4 * (m : ℝ) ≤ v → 2 * (v₁ * vk ρ₀) ≤ v → (∀ j ∈ J, lo ≤ j ∧ j ≤ m) → m ≤ 20 * J.card → (∀ j ∈ J, (P (W.badHyp o ψ a D (.lm cap η ζ₀) B (v - j))).toReal ≤ p₁) →
        ∀ (K c δ : ℝ) (x : ℝ≥0∞), 0 < K → 0 < c → 0 ≤ δ → δ ≤ η * rad m →
          ((∀ j ∈ J, kap ψ q a v j ≤ K) → P {ω | ¬ GeoPart (W.M D ω) (W.T o ψ a v ω) R M c δ} ≤ x →
            P {ω | ¬ GeoPart (W.M D ω) (W.T o ψ a v ω) R M (Itr.step e ζ lam c K) (1000 * rad lo)} ≤ x + ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))) ∧
          ((∀ j ∈ J, (kap ψ q a v j)⁻¹ ≤ K) → P {ω | ¬ GeoPart (W.T o ψ a v ω) (W.M D ω) R M c δ} ≤ x →
            P {ω | ¬ GeoPart (W.T o ψ a v ω) (W.M D ω) R M (Itr.step e ζ lam c K) (1000 * rad lo)} ≤ x + ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))))

theorem step_prob [NeZero d] {Cd : ℝ → ℝ → Prop} (hJ4 : StJ4 d) (hM : GMANY d Cd) (hr : GB4r d Cd) (hj : GB4j d Cd) (hl : GB5l d Cd) (hd : 2 ≤ d) (k : Option (NoiseKernel d)) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ ∀ e ζ : ℝ, 0 < e → 0 < ζ → StepP d k ψ q D Λ p₀ e ζ lam := by
  obtain ⟨p₁, hp₁, hr⟩ := hr hd k
  obtain ⟨p₂, hp₂, hj⟩ := hj hd k
  obtain ⟨p₃, hp₃, hl⟩ := hl hd k
  obtain ⟨pM, hpM, hM⟩ := hM hd k (1 / 4) (1 / 20) 1 (by norm_num) (by norm_num)
  refine ⟨min p₁ (min p₂ p₃), lt_min hp₁ (lt_min hp₂ hp₃), fun ψ q D hq hD Λ hΛ => ?_⟩
  obtain ⟨B, b, hB, hb, hM⟩ := hM ψ (psi_pos hD)
  obtain ⟨A₀, cl, Cl, vl, hA₀, hcl, hCl, hvl, hl⟩ := hl ψ q D hq hD Λ hΛ
  set A₁ : ℝ := (2 : ℝ) ^ (240 * (A₀ + 1)) with hA₁
  have hA1 : 1 < A₁ := Real.one_lt_rpow one_lt_two (by linarith)
  have hlogA : Real.log A₁ = 240 * (A₀ + 1) * Real.log 2 := Real.log_rpow two_pos _
  have hexp := Real.exp_pos b
  set τ : ℝ := (Real.exp b)⁻¹ / (4 * A₁) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨H₀, vr, hH₀, hvr, hr⟩ := hr ψ q D hq hD Λ τ (pM / 3) hΛ hτ0 (by linarith)
  obtain ⟨Cj, hCj, hj⟩ := hj ψ q D hq hD Λ hΛ
  set H : ℝ := max H₀ 1 with hHdef
  have hH1 : 1 ≤ H := le_max_right _ _
  have hH' : 1 ≤ H * Real.exp b := one_le_mul_of_one_le_of_one_le hH1 (Real.one_le_exp hb)
  set H' : ℝ := H * Real.exp b with hH'def
  have hH'0 : 0 < H' := by linarith
  have hτA : 4 * (τ * Real.exp b) * A₁ ≤ 1 := le_of_eq (by rw [hτ]; field_simp)
  refine ⟨H'⁻¹ / (2 * H'), by positivity, ?_, fun e ζ he hζ => ?_⟩
  · rw [div_le_one (by positivity)]
    exact (inv_le_one_of_one_le₀ hH').trans (by linarith)
  set C' : ℝ := Cj * Real.exp b with hC'
  have hC'0 : 0 < C' := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * C' / e)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0' : 0 < N := by exact_mod_cast hN0
  have hNe : 4 * C' / N ≤ e := by rw [div_le_iff₀ hN0]; rw [div_le_iff₀ he] at hN; linarith
  obtain ⟨η₀, vj, hη₀, hvj, hj⟩ := hj N (pM / 3) (by linarith)
  set η : ℝ := min η₀ (1 / 200) with hη
  have hη0 : 0 < η := lt_min hη₀ (by norm_num)
  set ζ₀ : ℝ := ζ / (2 * (1 + H')) with hζ₀
  have hζ₀0 : 0 < ζ₀ := by positivity
  have hζe : 2 * ζ₀ * (1 + 1 / H'⁻¹) = ζ := by rw [hζ₀, one_div, inv_inv]; field_simp
  obtain ⟨vm, CM, hvm, hCM, hM⟩ := hM (tst H τ η Cj (4 * H') ζ₀ N) ⟨⟨by linarith, hτ0⟩, ⟨hη0, hCj⟩, by positivity, hη0, hζ₀0⟩
  set v₁ : ℝ := max (max vr vj) (max vl vm) with hv₁
  refine ⟨B, 4 * H', η, ζ₀, pM / 3, min 1 cl, v₁, hB, by positivity, hη0, hζ₀0, by linarith, lt_min one_pos hcl, hvr.trans ((le_max_left _ _).trans (le_max_left _ _)), fun R M => ?_⟩
  set R' : ℝ := max R 1 with hR'
  have hR1 : 1 ≤ R' := le_max_right _ _
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (Real.log (max M 1) / Real.log 2)
  refine ⟨CM * (R' + 1) ^ d + Cl * R' ^ d, max m₁ 1, by positivity, ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF lo m J hm hlo hmv hv hJ hcard hlm K c δ x hK hc hδ hδ'
  have hvk := four_le_vk ρ₀
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hle : ∀ v₂, v₂ ≤ v₁ → ∀ w, v / 2 ≤ w → v₂ * vk ρ₀ ≤ w := fun v₂ h w hw => (mul_le_mul_of_nonneg_right h (by linarith)).trans (by linarith)
  have hdep : ∀ j ∈ J, v / 2 ≤ v - j := fun j hj => by
    have : (j : ℝ) ≤ m := by exact_mod_cast (hJ j hj).2
    linarith
  have hJ0 : J.Nonempty := Finset.card_pos.1 (by have := (le_max_right _ _).trans hm; omega)
  have hcard' : (m : ℝ) ≤ 20 * J.card := by exact_mod_cast hcard
  -- MANY
  have e1 := hM q D hq hD P W hW o ρ₀ hF.adm a hF.nrm v (R' + 1) m J (by linarith) (fun j hjJ => by
    have hjm := hJ j hjJ
    have h5 : (8 : ℝ) ≤ j := by exact_mod_cast hlo.trans hjm.1
    refine ⟨hjm.2, hle vm ((le_max_right _ _).trans (le_max_right _ _)) _ (hdep j hjJ), ?_⟩
    have h1 := bad_tst W o ψ a D (H₀ := H₀) (H := H) (η₀ := η₀) (η := η) (τ := τ) (C := Cj) (N := N) (cap := 4 * H') (ζ := ζ₀) (B := B) (v := v - j) (p := pM / 3) hH₀ (le_max_left _ _) (min_le_left _ _) (by linarith)
      (hr P W hW o ρ₀ a _ (hF.mono (by linarith) le_rfl (min_le_left _ _) (by linarith)) (hle vr ((le_max_left _ _).trans (le_max_left _ _)) _ (hdep j hjJ)))
      (hj P W hW o ρ₀ a _ (hF.mono (by linarith) le_rfl ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)) (hle vj ((le_max_right _ _).trans (le_max_left _ _)) _ (hdep j hjJ)))
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)).2 (hlm j hjJ))
    rwa [show 3 * (pM / 3) = pM by ring] at h1) (by linarith)
  -- B5l
  have e2 := hl P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl ((min_le_right _ _).trans (min_le_right _ _)) le_rfl) (hle vl ((le_max_left _ _).trans (le_max_right _ _)) _ (by linarith)) m R' (by exact_mod_cast hm1) hmv hR1
  have e3 : P {ω | ¬ EucCont (W.M D ω)} = 0 := by
    have h1 := Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF
    exact measure_mono_null (fun ω hω h => hω (eucCont_of h)) (ae_iff.1 h1)
  set S₁ : Set Ω := {ω | ∃ z ∈ mesh d m ∩ cbox 0 (R' + 1), 1 / 4 * (J.card : ℝ) < ({j | j ∈ J ∧ ¬ ((tst H τ η Cj (4 * H') ζ₀ N).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} with hS₁
  set S₂ : Set Ω := {ω | ¬ (LongGE (W.M D ω) R' (rad m) ((2 : ℝ) ^ (-(A₀ * m))) ∧ LongGE (W.T o ψ a v ω) R' (rad m) ((2 : ℝ) ^ (-(A₀ * m))))} with hS₂
  have hS : P (S₁ ∪ (S₂ ∪ {ω | ¬ EucCont (W.M D ω)})) ≤ ENNReal.ofReal ((CM * (R' + 1) ^ d + Cl * R' ^ d) * (2 : ℝ) ^ (-(min 1 cl * m))) := by
    refine (measure_union_le _ _).trans ((add_le_add e1 ((measure_union_le _ _).trans (add_le_add e2 e3.le))).trans ?_)
    rw [add_zero]
    exact rate_add (by positivity) (by positivity) (by linarith)
  -- numbers
  have hlo' : 200 * (rad lo : ℝ) ≤ 1 := by
    have h1 := rad_anti hlo
    rw [rad_eq 8] at h1
    norm_num at h1
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnum : 3 * (Real.log (max M 1) - Real.log ((2 : ℝ) ^ (-(A₀ * m)))) ≤ J.card / 4 * Real.log A₁ := by
    have h1 : Real.log (max M 1) ≤ m * Real.log 2 := (div_le_iff₀ hlog2).1 (hm₁.trans (by exact_mod_cast (le_max_left _ _).trans hm))
    rw [Real.log_rpow two_pos, hlogA]
    exact num_ok hA₀ hlog2 h1 hcard'
  have hstep : (1 + 4 * C' / N) * max ((1 - H'⁻¹ / (2 * H')) * c + H'⁻¹ / (2 * H') * ((1 + 2 * ζ₀ * (1 + 1 / H'⁻¹)) * K)) ((1 + 2 * ζ₀ * (1 + 1 / H'⁻¹)) * K) ≤ Itr.step e ζ (H'⁻¹ / (2 * H')) c K := by
    rw [hζe, Itr.step, mul_assoc (H'⁻¹ / (2 * H'))]
    exact mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_right (by positivity))
  -- the two directions
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun hκ hx => fin_union hx hS fun ω hω hg => ?_, fun hκ hx => fin_union hx hS fun ω hω hg => ?_⟩
  all_goals
    simp only [mem_union, not_or, hS₂, Set.mem_ofPred_eq, not_not] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    have h1' : ∀ z ∈ mesh d m ∩ cbox 0 (R' + 1), ({j | j ∈ J ∧ ¬ ((tst H τ η Cj (4 * H') ζ₀ N).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ) ≤ 1 / 4 * J.card :=
      fun z hz => not_lt.1 fun h => h1 ⟨z, hz, h⟩
  · exact GeoPart.mono (step_det hJ4 hd1 h3 (eucCont_T W o ψ a v ω) hH' (by positivity) hA1 hτA hK hη0 (min_le_right _ _) (by positivity : 0 < 2 * ζ₀) hC'0 hc hN0' hδ hδ' hJ hJ0 hlo' (Real.rpow_pos_of_pos two_pos _) h2.1 hnum
      (fun z hz => (cnt fun j hj h h' => h ((lvl_of_at hF.nrm h').1 (hκ j hj))).trans (h1' z hz)) hg) hstep le_rfl
  · exact GeoPart.mono (step_det hJ4 hd1 (eucCont_T W o ψ a v ω) h3 hH' (by positivity) hA1 hτA hK hη0 (min_le_right _ _) (by positivity : 0 < 2 * ζ₀) hC'0 hc hN0' hδ hδ' hJ hJ0 hlo' (Real.rpow_pos_of_pos two_pos _) h2.2 hnum
      (fun z hz => (cnt fun j hj h h' => h ((lvl_of_at hF.nrm h').2 (hκ j hj))).trans (h1' z hz)) hg) hstep le_rfl

end AlmostSureLFPP.Con
