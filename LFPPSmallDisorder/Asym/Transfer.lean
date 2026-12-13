import LFPPSmallDisorder.Defs.Profile
import LFPPSmallDisorder.Asym.Prop41
import LFPPSmallDisorder.Entropy.Moments

/-!
# P5d — Transfer to the asymptotic constant: SD §5.6, (5.25)–(5.27) and (1.9)

Write `w = w_{n,m+1}` (host `HigherDimLFPP.wN`), `β = β_{n,m+1}` (host `HigherDimLFPP.betaN`),
`A = A_{n,m+1}` and `E(f)` for the energy.

* `SD:eq5.25#family` (`P5d.exists_sep_net`, `P5d.exists_family`): for `0 < a ≤ min(1, a_T)` there
  is a finite family `T` of the unit energy ball of `V_n(ℝ^m)` with `#T ≥ 2`, `a`-separated in `L¹`,
  of `L¹` diameter `≤ 2`.  It is a maximal `a`-separated subfamily (containing `0` and a fixed tent
  of `L¹` norm `a_T`) of a finite family `G` whose expected maximum is within `ε` of `w`; so `T` is
  an `L¹` `a`-net of `G`.
* `SD:eq5.25` (`P5d.gEM_le_wF_add`, `P5d.exists_family`): `0 ≤ w − w_T ≤ 2 · 100 (m 2ⁿ a log(100/a))^{1/2}`,
  by the net comparison on one Gram realization and E2 (`Modulus.modulus_le`, SD (5.24)).
* `SD:eq5.26` (`P5d.betaN_sub_le`, `P5d.exists_err_const`): `β − 3 (w_T/4)^{4/3} ≤ (w/4)^{1/3} (w − w_T)`
  (Bernoulli / mean value), and at `a = 2⁻ⁿ`, with `w ≤ C m^{1/2} n^{3/4}` (E3, `Moments.wN_le`),
  this is `≤ K m^{2/3} n^{3/4}`.
* `SD:eq5.27#premises`, `SD:eq5.27` (`P5d.kappa_ge_of_family`): P4 (`P_P4_prop41`) with `D = 2`,
  `a = 2⁻ⁿ`, `b = n + k` (`k ≥ 3`): `θ = 2·2⁻ᵇ/(2⁻ⁿ(1 − 2⁻ᵇ)) ≤ 4·2⁻ᵏ < 1`, so
  `c_k^{2/3} · 3 (w_T/4)^{4/3} / ((n + k) log 2) ≤ κ_{m+1}`, `c_k = (1 − 4·2⁻ᵏ)/(1 + 4·2⁻ᵏ)`.
* `SD:eq1.9#fixed-n` (`P5d.liminf_fixed_n`): at fixed `n` and `k`, from the lower bound on `A/m^{2/3}`
  (P5e's form) and (5.23) (`Moments.tendsto_A_sub_betaN`):
  `liminf_m κ_{m+1}/m^{2/3} ≥ c_k^{2/3} (C∞ n log 2 − C log(n+2) − K n^{3/4}) / ((n + k) log 2)`.
* `SD:eq1.9#liminf` (`P_P5d_liminf_kappa_ge_of`): `k → ∞` (`c_k → 1`), then `n → ∞`.

Deviation from SD's parameters (SIMPLER): `a_n = 2⁻ⁿ` and `b = n + k` with `k` sent to infinity after
`n`, instead of `a_n = 2⁻ⁿ(n+2)⁻⁴`, `b_n = n + ⌈5 log₂(n+2)⌉ + 3`.  The error of (5.26) is then
`O(n^{3/4}) m^{2/3} = o(n) m^{2/3}`, which suffices after division by `b log 2`.

Early start: P5e (`P_P5e_prop51`) has not landed, so its probe statement is the hypothesis of
`P_P5d_liminf_kappa_ge_of`.

Source: SD l. 1132–1211; LS-PROOFS-45 P45-5.6d–f.  Packet P-LS-P5d of `planning/PACKETS-LS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd A kappa Vg gCov energy wN eN betaN)
open LQGDimension (gaussianExpectedMax vecExpectedMax)

namespace P5d

/-! ## The `L¹` distance on the unit energy ball -/

lemma l1_comm {E : Type} [NormedAddCommGroup E] (f g : ℝ → E) : l1 f g = l1 g f := by
  unfold l1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [norm_sub_rev]

lemma l1_self {E : Type} [NormedAddCommGroup E] (f : ℝ → E) : l1 f f = 0 := by
  simp [l1]

/-- The unit energy ball has `L¹` diameter at most `2`. -/
lemma l1_le_two {m n : ℕ} (f g : Vg (Rd m) n) (hf : energy (f : ℝ → Rd m) ≤ 1)
    (hg : energy (g : ℝ → Rd m) ≤ 1) : l1 (f : ℝ → Rd m) g ≤ 2 := by
  have h1 : l1 (f : ℝ → Rd m) g ≤ Real.sqrt (energy ((f : ℝ → Rd m) - (g : ℝ → Rd m))) :=
    HigherDimLFPP.Var.integral_norm_le_sqrt_energy (HigherDimLFPP.Var.sub_mem_Vg f.2 g.2)
  have e1 : ‖Modulus.slopeVec m n f‖ ^ 2 = energy (f : ℝ → Rd m) := Modulus.norm_slopeVec_sq f.2
  have e2 : ‖Modulus.slopeVec m n g‖ ^ 2 = energy (g : ℝ → Rd m) := Modulus.norm_slopeVec_sq g.2
  have e3 : ‖Modulus.slopeVec m n f - Modulus.slopeVec m n g‖ ^ 2 =
      energy ((f : ℝ → Rd m) - (g : ℝ → Rd m)) := by
    rw [← Modulus.slopeVec_sub, Modulus.norm_slopeVec_sq (HigherDimLFPP.Var.sub_mem_Vg f.2 g.2)]
  have n1 : ‖Modulus.slopeVec m n f‖ ≤ 1 := by nlinarith [norm_nonneg (Modulus.slopeVec m n f)]
  have n2 : ‖Modulus.slopeVec m n g‖ ≤ 1 := by nlinarith [norm_nonneg (Modulus.slopeVec m n g)]
  have n3 : ‖Modulus.slopeVec m n f - Modulus.slopeVec m n g‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  have h4 : energy ((f : ℝ → Rd m) - (g : ℝ → Rd m)) ≤ 2 ^ 2 := by
    rw [← e3]
    exact pow_le_pow_left₀ (norm_nonneg _) n3 2
  calc l1 (f : ℝ → Rd m) g ≤ Real.sqrt (energy ((f : ℝ → Rd m) - (g : ℝ → Rd m))) := h1
    _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 := Real.sqrt_sq (by norm_num)

/-! ## A maximal separated family (`SD:eq5.25#family`) -/

/-- **A maximal `a`-separated subfamily** (in `L¹`) of a finite family `P`, containing two given
points `z, t` of `P` with `‖z − t‖₁ ≥ a`; by maximality it is an `a`-net of `P`. -/
theorem exists_sep_net {m n : ℕ} (P : Finset (Vg (Rd m) n)) {z t : Vg (Rd m) n}
    (hz : z ∈ P) (ht : t ∈ P) {a : ℝ} (ha : 0 < a) (hzt : a ≤ l1 (z : ℝ → Rd m) t) :
    ∃ T : Finset (Vg (Rd m) n), T ⊆ P ∧ z ∈ T ∧ t ∈ T ∧
      (∀ f ∈ T, ∀ g ∈ T, f ≠ g → a ≤ l1 (f : ℝ → Rd m) g) ∧
      ∀ g ∈ P, ∃ f ∈ T, l1 (g : ℝ → Rd m) f ≤ a := by
  classical
  set Sep : Finset (Vg (Rd m) n) → Prop := fun T =>
    z ∈ T ∧ t ∈ T ∧ ∀ f ∈ T, ∀ g ∈ T, f ≠ g → a ≤ l1 (f : ℝ → Rd m) g with hSep
  have h2 : Sep {z, t} := by
    refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
    intro f hf g hg hfg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
    rcases hf with hf | hf <;> rcases hg with hg | hg <;> rw [hf, hg] at hfg ⊢
    · exact absurd rfl hfg
    · exact hzt
    · rw [l1_comm]
      exact hzt
    · exact absurd rfl hfg
  have hne : (P.powerset.filter Sep).Nonempty :=
    ⟨{z, t}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset hz (Finset.singleton_subset_iff.2 ht)), h2⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image (P.powerset.filter Sep) Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hTmem
  obtain ⟨hTP, hzT, htT, hTsep⟩ := hTmem
  refine ⟨T, hTP, hzT, htT, hTsep, fun g hg => ?_⟩
  by_contra hcon
  push Not at hcon
  have hgT : g ∉ T := fun h => by
    have := hcon g h
    rw [l1_self] at this
    linarith
  have hsep' : Sep (insert g T) := by
    refine ⟨Finset.mem_insert_of_mem hzT, Finset.mem_insert_of_mem htT, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx]
      exact (hcon y hy).le
    · rw [hy, l1_comm]
      exact (hcon x hx).le
    · exact hTsep x hx y hy hxy
  have := hTmax (insert g T)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hg hTP), hsep'⟩)
  rw [Finset.card_insert_of_notMem hgT] at this
  omega

/-! ## The tent profile: a second point at fixed `L¹` distance from `0` -/

/-- `a_T = ∫₀¹ ‖tent(x)‖ dx` for the unit tent `x ↦ max(0, min(x, 1 − x))` (`= 1/4`; only positivity
is used). -/
def aT : ℝ := ∫ x in (0 : ℝ)..1, ‖HigherDimLFPP.Var.tentProf (1 : ℝ) x‖

lemma aT_pos : 0 < aT := HigherDimLFPP.Var.integral_norm_tentProf_pos one_ne_zero

/-- The unit tent in the direction of the first coordinate, as an element of `V_n(ℝ^m)`. -/
def tentV (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : Vg (Rd m) n :=
  ⟨HigherDimLFPP.Var.tentProf (EuclideanSpace.single (⟨0, by omega⟩ : Fin m) (1 : ℝ)),
    HigherDimLFPP.Var.tentProf_mem_Vg _ hn⟩

lemma energy_tentV_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    energy ((tentV m n hm hn : Vg (Rd m) n) : ℝ → Rd m) ≤ 1 := by
  show energy (HigherDimLFPP.Var.tentProf _) ≤ 1
  rw [HigherDimLFPP.Var.energy_tentProf]
  norm_num [PiLp.norm_single]

lemma l1_zero_tentV {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l1 (((⟨0, HigherDimLFPP.Var.zero_mem_Vg n⟩ : Vg (Rd m) n)) : ℝ → Rd m) (tentV m n hm hn) = aT := by
  unfold l1 aT
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [tentV, HigherDimLFPP.Var.tentProf, norm_smul]

/-! ## Expected maxima on the unit energy ball -/

lemma wF_nonneg {m n : ℕ} (T : Finset (Vg (Rd m) n)) (hT : T.Nonempty) : 0 ≤ wF T := by
  obtain ⟨v, -, hvb⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax T
    (fun f g => gCov (f : ℝ → Rd m) g) (HigherDimLFPP.Var.gCov_psdOn_Vg n T)
  unfold wF
  rw [hvb]
  exact P4.vecEM_zero_nonneg T hT v

lemma wF_le_wN {m n : ℕ} (hm : 1 ≤ m) (T : Finset (Vg (Rd m) n))
    (hT : ∀ f ∈ T, energy (f : ℝ → Rd m) ≤ 1) : wF T ≤ wN n (m + 1) := by
  have h := HigherDimLFPP.Var.le_Wg (E := Rd m) (n := n) (r := 1) T hT
  rw [← Modulus.Wg_coe_toReal hm n] at h
  exact EReal.coe_le_coe_iff.1 h

/-- A finite family of the unit energy ball whose expected maximum is within `ε` of `w_{n,m+1}`. -/
lemma exists_near_wN {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (Vg (Rd m) n), (∀ f ∈ G, energy (f : ℝ → Rd m) ≤ 1) ∧
      wN n (m + 1) - ε < gaussianExpectedMax G (fun f g => gCov (f : ℝ → Rd m) g) 0 := by
  have hW := Modulus.Wg_coe_toReal hm n
  have e : wN n (m + 1) = (HigherDimLFPP.Wg (Rd m) n 1).toReal := rfl
  have hlt : ((wN n (m + 1) - ε : ℝ) : EReal) < HigherDimLFPP.Wg (Rd m) n 1 := by
    rw [← hW]
    exact EReal.coe_lt_coe_iff.2 (by rw [e]; linarith)
  unfold HigherDimLFPP.Wg at hlt
  obtain ⟨G, hG⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hGb, hG'⟩ := lt_iSup_iff.1 hG
  exact ⟨G, hGb, EReal.coe_lt_coe_iff.1 hG'⟩

/-- **The net comparison** (SD (5.25), one family): if every `g ∈ G` has a point `π g ∈ T` with
`‖g − π g‖₁ ≤ a` (all in the unit energy ball), then
`E max_G G ≤ w_T + 100 (m 2ⁿ a log(100/a))^{1/2}` (E2, `Modulus.modulus_le`, on the pairs `(g, π g)`). -/
theorem gEM_le_wF_add {m n : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (G T : Finset (Vg (Rd m) n)) (π : Vg (Rd m) n → Vg (Rd m) n)
    (hG : ∀ f ∈ G, energy (f : ℝ → Rd m) ≤ 1) (hT : ∀ f ∈ T, energy (f : ℝ → Rd m) ≤ 1)
    (hTne : T.Nonempty) (hπ : ∀ g ∈ G, π g ∈ T ∧ l1 (g : ℝ → Rd m) (π g) ≤ a) :
    gaussianExpectedMax G (fun f g => gCov (f : ℝ → Rd m) g) 0 ≤
      wF T + 100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a)) := by
  classical
  have hE0 : 0 ≤ 100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a)) := by positivity
  have hT0 := wF_nonneg T hTne
  rcases G.eq_empty_or_nonempty with rfl | hGne
  · rw [HigherDimLFPP.Var.gEM_empty]
    linarith
  set U : Finset (Vg (Rd m) n) := G ∪ T with hU
  have hGU : G ⊆ U := Finset.subset_union_left
  have hTU : T ⊆ U := Finset.subset_union_right
  obtain ⟨v, hv, -⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax U
    (fun f g => gCov (f : ℝ → Rd m) g) (HigherDimLFPP.Var.gCov_psdOn_Vg n U)
  have eG : gaussianExpectedMax G (fun f g => gCov (f : ℝ → Rd m) g) 0 =
      vecExpectedMax G v (fun _ => 0) :=
    HigherDimLFPP.Var.gEM_eq_vec_of_subset hGU _ v hv 0
  have eT : wF T = vecExpectedMax T v (fun _ => 0) :=
    HigherDimLFPP.Var.gEM_eq_vec_of_subset hTU _ v hv (fun _ => 0)
  set S : Finset (Vg (Rd m) n × Vg (Rd m) n) := G.image (fun g => (g, π g)) with hS
  have hSU : ∀ p ∈ S, p.1 ∈ U ∧ p.2 ∈ U := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hGU hg, hTU (hπ g hg).1⟩
  have hSb : ∀ p ∈ S, energy (p.1 : ℝ → Rd m) ≤ 1 ∧ energy (p.2 : ℝ → Rd m) ≤ 1 ∧
      l1 (p.1 : ℝ → Rd m) p.2 ≤ a := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hG g hg, hT _ (hπ g hg).1, (hπ g hg).2⟩
  have hmod := Modulus.modulus_le hm ha ha1 S hSb
  set u : Vg (Rd m) n × Vg (Rd m) n → EuclideanSpace ℝ U := fun p => v p.1 - v p.2 with hu
  have hgram : gaussianExpectedMax S
        (fun p p' => gCov (p.1 : ℝ → Rd m) p'.1 - gCov (p.1 : ℝ → Rd m) p'.2
          - gCov (p.2 : ℝ → Rd m) p'.1 + gCov (p.2 : ℝ → Rd m) p'.2) (fun _ => 0) =
      vecExpectedMax S u (fun _ => 0) := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    refine LQGDimension.gaussianExpectedMax_congr S _ (fun p hp q hq => ?_)
    obtain ⟨hp1, hp2⟩ := hSU p hp
    obtain ⟨hq1, hq2⟩ := hSU q hq
    simp only [hu, inner_sub_left, inner_sub_right]
    rw [hv _ hp1 _ hq1, hv _ hp1 _ hq2, hv _ hp2 _ hq1, hv _ hp2 _ hq2]
    ring
  rw [hgram, LQGDimension.L23.vecExpectedMax_zero_eq] at hmod
  rw [eG, eT, LQGDimension.L23.vecExpectedMax_zero_eq, LQGDimension.L23.vecExpectedMax_zero_eq]
  have hpt : ∀ x : EuclideanSpace ℝ U, (⨆ g : G, ⟪v g, x⟫) ≤
      (⨆ f : T, ⟪v f, x⟫) + ⨆ p : S, ⟪u p, x⟫ := by
    intro x
    refine LQGDimension.L23.fsup_le' hGne (g := fun g => ⟪v g, x⟫) fun g hg => ?_
    have h1 : ⟪v (π g), x⟫ ≤ ⨆ f : T, ⟪v f, x⟫ :=
      LQGDimension.L23.le_fsup (fun f => ⟪v f, x⟫) (hπ g hg).1
    have h2 : ⟪u (g, π g), x⟫ ≤ ⨆ p : S, ⟪u p, x⟫ :=
      LQGDimension.L23.le_fsup (fun p => ⟪u p, x⟫) (Finset.mem_image_of_mem (fun g => (g, π g)) hg)
    have h3 : ⟪u (g, π g), x⟫ = ⟪v g, x⟫ - ⟪v (π g), x⟫ := inner_sub_left _ _ _
    show ⟪v g, x⟫ ≤ _
    linarith
  have hint1 := LQGDimension.L23.integrable_fsup_inner G v
  have hint2 := LQGDimension.L23.integrable_fsup_inner T v
  have hint3 := LQGDimension.L23.integrable_fsup_inner S u
  calc ∫ x, (⨆ g : G, ⟪v g, x⟫) ∂stdGaussian (EuclideanSpace ℝ U)
      ≤ ∫ x, ((⨆ f : T, ⟪v f, x⟫) + ⨆ p : S, ⟪u p, x⟫) ∂stdGaussian (EuclideanSpace ℝ U) :=
        integral_mono hint1 (hint2.add hint3) hpt
    _ = (∫ x, (⨆ f : T, ⟪v f, x⟫) ∂stdGaussian (EuclideanSpace ℝ U)) +
          ∫ x, (⨆ p : S, ⟪u p, x⟫) ∂stdGaussian (EuclideanSpace ℝ U) := integral_add hint2 hint3
    _ ≤ _ := by linarith

/-! ## SD (5.25): the family `T` -/

/-- **SD (5.25)** with the family of `SD:eq5.25#family`.  For `m, n ≥ 1` and `0 < a ≤ min(1, a_T)`
there is a finite family `T` of the unit energy ball of `V_n(ℝ^m)`, `#T ≥ 2`, `a`-separated and of
diameter `≤ 2` in `L¹`, with `0 ≤ w_T ≤ w_{n,m+1} ≤ w_T + 2 · 100 (m 2ⁿ a log(100/a))^{1/2}`. -/
theorem exists_family {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (haT : a ≤ aT) :
    ∃ T : Finset (Vg (Rd m) n), 2 ≤ T.card ∧ (∀ f ∈ T, energy (f : ℝ → Rd m) ≤ 1) ∧
      (∀ f ∈ T, ∀ g ∈ T, f ≠ g → a ≤ l1 (f : ℝ → Rd m) g) ∧
      (∀ f ∈ T, ∀ g ∈ T, l1 (f : ℝ → Rd m) g ≤ 2) ∧
      0 ≤ wF T ∧ wF T ≤ wN n (m + 1) ∧
      wN n (m + 1) - 2 * (100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a))) ≤ wF T := by
  classical
  have hlog : 0 < Real.log (100 / a) := Real.log_pos (by rw [lt_div_iff₀ ha]; linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hE : 0 < 100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a)) := by positivity
  obtain ⟨G, hGb, hGw⟩ := exists_near_wN hm n hE
  set z : Vg (Rd m) n := ⟨0, HigherDimLFPP.Var.zero_mem_Vg n⟩ with hz
  set t : Vg (Rd m) n := tentV m n hm hn with ht
  set P : Finset (Vg (Rd m) n) := insert z (insert t G) with hP
  have hzP : z ∈ P := Finset.mem_insert_self _ _
  have htP : t ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hGP : G ⊆ P := fun g hg => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)
  have hzt : a ≤ l1 (z : ℝ → Rd m) t := by
    rw [hz, ht, l1_zero_tentV hm hn]
    exact haT
  have hPb : ∀ f ∈ P, energy (f : ℝ → Rd m) ≤ 1 := by
    intro f hf
    rcases Finset.mem_insert.1 hf with hf | hf
    · rw [hf]
      show energy (0 : ℝ → Rd m) ≤ 1
      rw [HigherDimLFPP.Var.energy_zero]
      norm_num
    rcases Finset.mem_insert.1 hf with hf | hf
    · rw [hf]
      exact energy_tentV_le hm hn
    · exact hGb f hf
  obtain ⟨T, hTP, hzT, htT, hTsep, hTnet⟩ := exists_sep_net P hzP htP ha hzt
  have hTb : ∀ f ∈ T, energy (f : ℝ → Rd m) ≤ 1 := fun f hf => hPb f (hTP hf)
  have hzt' : z ≠ t := by
    intro h
    have h' := hzt
    rw [h, l1_self] at h'
    linarith
  have hT2 : 2 ≤ T.card := Finset.one_lt_card.2 ⟨z, hzT, t, htT, hzt'⟩
  set π : Vg (Rd m) n → Vg (Rd m) n := fun g =>
    if h : ∃ f ∈ T, l1 (g : ℝ → Rd m) f ≤ a then h.choose else z with hπ
  have hπG : ∀ g ∈ G, π g ∈ T ∧ l1 (g : ℝ → Rd m) (π g) ≤ a := by
    intro g hg
    have h := hTnet g (hGP hg)
    have e : π g = h.choose := dite_eq_left h
    rw [e]
    exact h.choose_spec
  have hcmp := gEM_le_wF_add hm ha ha1 G T π hGb hTb ⟨z, hzT⟩ hπG
  have hw0 := wF_nonneg T ⟨z, hzT⟩
  have hwle : wF T ≤ wN n (m + 1) := wF_le_wN hm T hTb
  refine ⟨T, hT2, hTb, hTsep, fun f hf g hg => l1_le_two f g (hTb f hf) (hTb g hg), hw0, hwle, ?_⟩
  linarith

/-! ## SD (5.26) -/

/-- Bernoulli: `x^{4/3} − y^{4/3} ≤ (4/3) x^{1/3} (x − y)` for `0 ≤ y ≤ x`. -/
lemma rpow_four_thirds_sub_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x ^ (4 / 3 : ℝ) - y ^ (4 / 3 : ℝ) ≤ 4 / 3 * x ^ (1 / 3 : ℝ) * (x - y) := by
  rcases (hy.trans hyx).eq_or_lt with hx0 | hx0
  · have hy0 : y = 0 := by linarith
    rw [← hx0, hy0]
    simp
  have hxne : x ≠ 0 := hx0.ne'
  have hs : -1 ≤ y / x - 1 := by
    have := div_nonneg hy hx0.le
    linarith
  have hb := one_add_mul_self_le_rpow_one_add hs (p := 4 / 3) (by norm_num)
  have e1 : 1 + (y / x - 1) = y / x := by ring
  rw [e1, Real.div_rpow hy hx0.le] at hb
  have hx43 : 0 < x ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [le_div_iff₀ hx43] at hb
  have e : x ^ (4 / 3 : ℝ) = x ^ (1 / 3 : ℝ) * x := by
    rw [← Real.rpow_add_one hxne]
    norm_num
  have e2 : (1 + 4 / 3 * (y / x - 1)) * x ^ (4 / 3 : ℝ) =
      x ^ (4 / 3 : ℝ) - 4 / 3 * x ^ (1 / 3 : ℝ) * (x - y) := by
    rw [e]
    field_simp
    ring
  linarith

/-- **SD (5.26)** (the mean value step): if `0 ≤ w_T ≤ w` and `w − δ ≤ w_T`, then
`β_{n,m+1} − 3 (w_T/4)^{4/3} ≤ (w/4)^{1/3} δ`. -/
lemma betaN_sub_le {m n : ℕ} {wf δ : ℝ} (h0 : 0 ≤ wf) (hle : wf ≤ wN n (m + 1))
    (hδ : wN n (m + 1) - δ ≤ wf) :
    betaN n (m + 1) - 3 * (wf / 4) ^ (4 / 3 : ℝ) ≤ (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) * δ := by
  have h := rpow_four_thirds_sub_le (div_nonneg h0 (by norm_num : (0 : ℝ) ≤ 4))
    (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 4))
  have hc : 0 ≤ (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (h0.trans hle) (by norm_num)) _
  have h2 : (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) * (wN n (m + 1) - wf) ≤
      (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) * δ :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have e : betaN n (m + 1) = 3 * (wN n (m + 1) / 4) ^ (4 / 3 : ℝ) := rfl
  rw [e]
  linarith

/-- The error of (5.26) at `a = 2⁻ⁿ`: `(w/4)^{1/3} · 2 · 100 (m log(100 · 2ⁿ))^{1/2}
≤ 2000 (C/4)^{1/3} m^{2/3} n^{3/4}` when `w ≤ C m^{1/2} n^{3/4}`. -/
lemma err_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw : wN n (m + 1) ≤ Cw * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ)) :
    (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) *
        (2 * (100 * Real.sqrt (m * 2 ^ n * (2 : ℝ)⁻¹ ^ n * Real.log (100 / (2 : ℝ)⁻¹ ^ n))))
      ≤ 2000 * (Cw / 4) ^ (1 / 3 : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 ≤ wN n (m + 1) := HigherDimLFPP.Var.wN_nonneg n (m + 1)
  have e2 : (m : ℝ) * 2 ^ n * (2 : ℝ)⁻¹ ^ n = m := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  have e3 : (100 : ℝ) / (2 : ℝ)⁻¹ ^ n = 100 * 2 ^ n := by
    rw [inv_pow, div_inv_eq_mul]
  have hlog : Real.log (100 / (2 : ℝ)⁻¹ ^ n) ≤ 100 * n := by
    rw [e3, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 100 ≤ 99 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    nlinarith
  have hsq : 2 * (100 * Real.sqrt (m * 2 ^ n * (2 : ℝ)⁻¹ ^ n * Real.log (100 / (2 : ℝ)⁻¹ ^ n))) ≤
      2000 * (Real.sqrt m * Real.sqrt n) := by
    rw [e2]
    have h1 : Real.sqrt (m * Real.log (100 / (2 : ℝ)⁻¹ ^ n)) ≤ Real.sqrt (m * (100 * n)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hm0.le)
    have h2 : Real.sqrt (m * (100 * n)) = 10 * (Real.sqrt m * Real.sqrt n) := by
      rw [show (m : ℝ) * (100 * n) = 10 ^ 2 * (m * n) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num), Real.sqrt_mul hm0.le]
    linarith
  have hQ : (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) ≤
      (Cw * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) / 4) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg hw0 (by norm_num)) (by linarith) (by norm_num)
  have key : (Cw * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) / 4) ^ (1 / 3 : ℝ) *
      (Real.sqrt m * Real.sqrt n) =
      (Cw / 4) ^ (1 / 3 : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
    have e1 : Cw * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) / 4 =
        (Cw / 4) * ((m : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      ring
    rw [e1, Real.mul_rpow (div_nonneg hCw (by norm_num)) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm0.le,
      ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have em : (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) ^ (1 / 2 * (1 / 3) : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm0]
      norm_num
    have en : (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 * (1 / 3) : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn0]
      norm_num
    rw [em, en]
    ring
  have hA0 : 0 ≤ (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg hw0 (by norm_num)) _
  have hmn : 0 ≤ Real.sqrt m * Real.sqrt n := by positivity
  calc (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) *
        (2 * (100 * Real.sqrt (m * 2 ^ n * (2 : ℝ)⁻¹ ^ n * Real.log (100 / (2 : ℝ)⁻¹ ^ n))))
      ≤ (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) * (2000 * (Real.sqrt m * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left hsq hA0
    _ ≤ (Cw * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) / 4) ^ (1 / 3 : ℝ) *
          (2000 * (Real.sqrt m * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = 2000 * ((Cw * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) / 4) ^ (1 / 3 : ℝ) *
          (Real.sqrt m * Real.sqrt n)) := by ring
    _ = 2000 * (Cw / 4) ^ (1 / 3 : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [key]
        ring

/-- **SD (5.26)**, error constant uniform in `m, n ≥ 1` (at `a = 2⁻ⁿ`). -/
lemma exists_err_const : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (wN n (m + 1) / 4) ^ (1 / 3 : ℝ) *
        (2 * (100 * Real.sqrt (m * 2 ^ n * (2 : ℝ)⁻¹ ^ n * Real.log (100 / (2 : ℝ)⁻¹ ^ n))))
      ≤ K * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨Cw, hCw⟩ := Moments.wN_le
  refine ⟨2000 * (max Cw 0 / 4) ^ (1 / 3 : ℝ), fun m n hm hn => ?_⟩
  have hw := hCw m n hm
  have hw' : wN n (m + 1) ≤ max Cw 0 * Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt m * (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right (le_max_left Cw 0) h1
    linarith
  exact err_le hm hn (le_max_right Cw 0) hw'

/-! ## SD (5.27): Proposition 4.1 applied to the family -/

/-- `c_k = (1 − 4·2⁻ᵏ)/(1 + 4·2⁻ᵏ)`, a lower bound for the factor `c` of Proposition 4.1. -/
def cK (k : ℕ) : ℝ := (1 - 4 * (2 : ℝ)⁻¹ ^ k) / (1 + 4 * (2 : ℝ)⁻¹ ^ k)

lemma cK_pos {k : ℕ} (hk : 3 ≤ k) : 0 < cK k := by
  have hs0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hs8 : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
    calc (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 8 := by norm_num
  unfold cK
  exact div_pos (by linarith) (by linarith)

lemma cK_le {X s : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 4 * s) :
    (1 - 4 * s) / (1 + 4 * s) ≤ (1 - X) / (1 + X) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **SD (5.27)** (`SD:eq5.27#premises` and `SD:eq5.27`): Proposition 4.1 (`P_P4_prop41`) for the family
`T` with `a = 2⁻ⁿ`, `D = 2`, `b = n + k`, `k ≥ 3`. -/
theorem kappa_ge_of_family {m n k : ℕ} (hm : 1 ≤ m) (hk : 3 ≤ k) (T : Finset (Vg (Rd m) n))
    (hT2 : 2 ≤ T.card) (hE : ∀ f ∈ T, energy (f : ℝ → Rd m) ≤ 1)
    (hsep : ∀ f ∈ T, ∀ g ∈ T, f ≠ g → (2 : ℝ)⁻¹ ^ n ≤ l1 (f : ℝ → Rd m) g)
    (hdiam : ∀ f ∈ T, ∀ g ∈ T, l1 (f : ℝ → Rd m) g ≤ 2) (hw0 : 0 ≤ wF T) :
    cK k ^ (2 / 3 : ℝ) * (3 * (wF T / 4) ^ (4 / 3 : ℝ)) / (((n + k : ℕ) : ℝ) * Real.log 2)
      ≤ kappa (m + 1) := by
  have hr0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hs8 : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
    calc (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 8 := by norm_num
  have hu : (2 : ℝ)⁻¹ ^ (n + k) = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k := pow_add _ _ _
  have hrs : (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by nlinarith
  have hrs0 : 0 < (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k := mul_pos hr0 hs0
  have hden : 0 < (2 : ℝ)⁻¹ ^ n * (1 - (2 : ℝ)⁻¹ ^ (n + k)) := by
    rw [hu]
    exact mul_pos hr0 (by linarith)
  have hX0 : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ (n + k) / ((2 : ℝ)⁻¹ ^ n * (1 - (2 : ℝ)⁻¹ ^ (n + k))) :=
    div_nonneg (by positivity) hden.le
  have hX : 2 * (2 : ℝ)⁻¹ ^ (n + k) / ((2 : ℝ)⁻¹ ^ n * (1 - (2 : ℝ)⁻¹ ^ (n + k))) ≤
      4 * (2 : ℝ)⁻¹ ^ k := by
    rw [div_le_iff₀ hden, hu]
    nlinarith
  have hθ : 2 * (2 : ℝ)⁻¹ ^ (n + k) / ((2 : ℝ)⁻¹ ^ n * (1 - (2 : ℝ)⁻¹ ^ (n + k))) < 1 := by
    linarith
  have h4 := P_P4_prop41 (m + 1) (by omega) n (n + k) (by omega) (by omega) T hT2 hE
    ((2 : ℝ)⁻¹ ^ n) 2 hr0 hsep hdiam hθ
  generalize 2 * (2 : ℝ)⁻¹ ^ (n + k) / ((2 : ℝ)⁻¹ ^ n * (1 - (2 : ℝ)⁻¹ ^ (n + k))) = X at h4 hX0 hX
  have hc : cK k ≤ (1 - X) / (1 + X) := cK_le hX0 hX
  have hc23 : cK k ^ (2 / 3 : ℝ) ≤ ((1 - X) / (1 + X)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (cK_pos hk).le hc (by norm_num)
  have hY : 0 ≤ (wF T / 4) ^ (4 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB : 0 < ((n + k : ℕ) : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast (show 0 < n + k by omega)) (Real.log_pos one_lt_two)
  calc cK k ^ (2 / 3 : ℝ) * (3 * (wF T / 4) ^ (4 / 3 : ℝ)) / (((n + k : ℕ) : ℝ) * Real.log 2)
      ≤ 3 * ((1 - X) / (1 + X)) ^ (2 / 3 : ℝ) * (wF T / 4) ^ (4 / 3 : ℝ) /
          (((n + k : ℕ) : ℝ) * Real.log 2) := by
        apply div_le_div_of_nonneg_right _ hB.le
        nlinarith
    _ ≤ kappa (m + 1) := h4

/-! ## SD (1.9) at fixed `n` (`SD:eq1.9#fixed-n`) -/

/-- **SD (1.9) at fixed `n`** (`SD:eq1.9#fixed-n`): there is `K` such that for every `n ≥ 1` with
`2⁻ⁿ ≤ a_T`, every `k ≥ 3` and every `C₅` for which `A_{n,m+1}/m^{2/3}` is eventually
`≥ C∞ n log 2 − C₅ log(n+2) − θ` (for all `θ > 0`; P5e's form, SD (5.18)), one has for every `θ > 0`,
eventually in `m`,
`c_k^{2/3} (C∞ n log 2 − C₅ log(n+2) − K n^{3/4}) / ((n + k) log 2) − θ ≤ κ_{m+1}/m^{2/3}`.
Combines (5.25)–(5.27) and (5.23) (`Moments.tendsto_A_sub_betaN`). -/
theorem liminf_fixed_n : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → (2 : ℝ)⁻¹ ^ n ≤ aT → ∀ k : ℕ, 3 ≤ k →
    ∀ C₅ : ℝ, (∀ θ : ℝ, 0 < θ → ∀ᶠ m : ℕ in atTop,
      Cinf * n * Real.log 2 - C₅ * Real.log (n + 2) - θ ≤ (A n (m + 1)).toReal / (m : ℝ) ^ (2 / 3 : ℝ)) →
    ∀ θ : ℝ, 0 < θ → ∀ᶠ m : ℕ in atTop,
      cK k ^ (2 / 3 : ℝ) * (Cinf * n * Real.log 2 - C₅ * Real.log (n + 2) - K * (n : ℝ) ^ (3 / 4 : ℝ))
        / (((n + k : ℕ) : ℝ) * Real.log 2) - θ ≤ kappa (m + 1) / (m : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨K, hK⟩ := exists_err_const
  refine ⟨K, fun n hn haT k hk C₅ hA θ hθ => ?_⟩
  have hB : 0 < ((n + k : ℕ) : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast (show 0 < n + k by omega)) (Real.log_pos one_lt_two)
  obtain ⟨c, hc⟩ : ∃ c, c = cK k ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = ((n + k : ℕ) : ℝ) * Real.log 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Cinf * n * Real.log 2 - C₅ * Real.log (n + 2) := ⟨_, rfl⟩
  rw [← hc, ← hBd, ← hP]
  rw [← hBd] at hB
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.rpow_pos_of_pos (cK_pos hk) _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c / B := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact div_pos hc0 hB
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁, θ₁ = θ / (2 * ρ) := ⟨_, rfl⟩
  have hθ₁0 : 0 < θ₁ := by
    rw [hθ₁]
    positivity
  have e2 : ρ * θ₁ = θ / 2 := by
    rw [hθ₁]
    field_simp
  filter_upwards [hA θ₁ hθ₁0, (Moments.tendsto_A_sub_betaN n).eventually (gt_mem_nhds hθ₁0),
    eventually_ge_atTop 1] with m hAm hgap hm
  rw [← hP] at hAm
  have hM : 0 < (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  rw [le_div_iff₀ hM] at hAm
  rw [div_lt_iff₀ hM] at hgap
  have ha0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have ha1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨T, hT2, hTE, hTsep, hTdiam, hw0, hwle, hwge⟩ := exists_family hm hn ha0 ha1 haT
  have hβ := betaN_sub_le hw0 hwle hwge
  have herr := hK m n hm hn
  have hκ := kappa_ge_of_family hm hk T hT2 hTE hTsep hTdiam hw0
  rw [← hc, ← hBd] at hκ
  have hκ' : ρ * (3 * (wF T / 4) ^ (4 / 3 : ℝ)) ≤ kappa (m + 1) := by
    rw [hρ, div_mul_eq_mul_div]
    exact hκ
  have h3Y : (P - K * (n : ℝ) ^ (3 / 4 : ℝ) - 2 * θ₁) * (m : ℝ) ^ (2 / 3 : ℝ) ≤
      3 * (wF T / 4) ^ (4 / 3 : ℝ) := by
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3Y hρ0.le
  have e3 : c * (P - K * (n : ℝ) ^ (3 / 4 : ℝ)) / B = ρ * (P - K * (n : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [hρ]
    ring
  rw [le_div_iff₀ hM, e3]
  have e4 : ρ * θ₁ * (m : ℝ) ^ (2 / 3 : ℝ) = θ / 2 * (m : ℝ) ^ (2 / 3 : ℝ) := by rw [e2]
  linarith

/-! ## SD (1.9): the lower limit (`SD:eq1.9#liminf`) -/

lemma tendsto_cK : Tendsto (fun k : ℕ => cK k ^ (2 / 3 : ℝ) * Cinf) atTop (𝓝 Cinf) := by
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto cK atTop (𝓝 ((1 - 4 * 0) / (1 + 4 * 0))) :=
    (tendsto_const_nhds.sub (h1.const_mul 4)).div (tendsto_const_nhds.add (h1.const_mul 4))
      (by norm_num)
  have h3 := (h2.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))).mul_const Cinf
  simpa using h3

lemma tendsto_bracket (c C₅ K : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c * (Cinf * n * Real.log 2 - C₅ * Real.log (n + 2) - K * (n : ℝ) ^ (3 / 4 : ℝ))
      / (((n + k : ℕ) : ℝ) * Real.log 2)) atTop (𝓝 (c * Cinf)) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero
    have hx : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    refine (h.comp hx).congr fun n => ?_
    simp only [Function.comp, pow_one, one_mul]
    congr 1
    ring
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) / (n + k)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (k : ℝ)
  have hlim : Tendsto (fun n : ℕ => c * (Cinf - (C₅ * (Real.log ((n : ℝ) + 2) / n) +
      K * (n : ℝ) ^ (-(1 / 4 : ℝ))) / Real.log 2) * ((n : ℝ) / (n + k))) atTop
      (𝓝 (c * (Cinf - (C₅ * 0 + K * 0) / Real.log 2) * 1)) :=
    ((tendsto_const_nhds.sub (((h1.const_mul C₅).add (h2.const_mul K)).div_const _)).const_mul c).mul h3
  rw [show c * (Cinf - (C₅ * 0 + K * 0) / Real.log 2) * 1 = c * Cinf by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by
    rw [← Real.rpow_add_one hn0.ne']
    norm_num
  have hnk : (0 : ℝ) < n + k := by positivity
  push_cast
  rw [e]
  field_simp
  ring

end P5d

/-- **P5d, early start** (SD §5.6: (5.25)–(5.27), (1.9)#fixed-n, #liminf): the lower limit
`liminf_d κ_d/(d − 1)^{2/3} ≥ C∞`, from P5e's probe statement (SD Proposition 5.1, eventual form),
taken verbatim as the hypothesis `hP5e` while `P_P5e_prop51` has not landed. -/
theorem P_P5d_liminf_kappa_ge_of
    (hP5e : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ, 0 < θ →
      ∀ᶠ m : ℕ in atTop,
        Cinf * n * Real.log 2 - C * Real.log (n + 2) - θ ≤ (A n (m + 1)).toReal / (m : ℝ) ^ (2 / 3 : ℝ))
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ d : ℕ in atTop, Cinf - θ ≤ kappa d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₅, n₀, hP⟩ := hP5e
  obtain ⟨K, hK⟩ := P5d.liminf_fixed_n
  have hθ3 : 0 < θ / 3 := by positivity
  obtain ⟨k, hk1, hk3⟩ := ((P5d.tendsto_cK.eventually
    (lt_mem_nhds (by linarith : Cinf - θ / 3 < Cinf))).and (eventually_ge_atTop 3)).exists
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ :=
    (((P5d.tendsto_bracket (P5d.cK k ^ (2 / 3 : ℝ)) C₅ K k).eventually
      (lt_mem_nhds (by linarith : P5d.cK k ^ (2 / 3 : ℝ) * Cinf - θ / 3 <
        P5d.cK k ^ (2 / 3 : ℝ) * Cinf))).and
      ((eventually_ge_atTop n₀).and ((eventually_ge_atTop 1).and
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).eventually (ge_mem_nhds P5d.aT_pos))))).exists
  have hm := hK n hn3 hn4 k hk3 C₅ (hP n hn2) (θ / 3) hθ3
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hm
  refine Filter.eventually_atTop.2 ⟨M + 1, fun d hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h := hM m (by omega)
  have e : ((m + 1 : ℕ) : ℝ) - 1 = m := by
    push_cast
    ring
  rw [e]
  linarith

end LFPPSmallDisorder
