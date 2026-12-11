import ParameterizedWalk.Walk.KilledChain
import ReflectedWalk.Coupling

/-!
# The set of times before hitting `A` and sums and products over it

Deterministic statements about one consistent family of paths `Y`, with the index set `Ξ` of [GS25, §3.3] represented by
the realised addresses of `ReflectedWalk.IndexSet`.

* `xiBefore`: `Ξ_A = {ξ : X_ζ ∉ A for all ζ ≤ ξ}`, Paper (2.12);
* `IsFirstHit`, `xiHit`: `τ_A` and `X_{τ_A}`, Paper (2.13);
* `xiProd`: `∏_{ξ ∈ Ξ_A} d(X_ξ)` for `0 ≤ d ≤ 1`, as the infimum of the finite subproducts;
* `xiSum`: `∑_{ξ ∈ Ξ_A} f(X_ξ)` in `ℝ≥0∞`;
* `levelVisits`: the visits to `Gₙ` before `τ_A`, read off the level-`n` path (Setup 2.5.A (F1));
* `tendsto_killProd_restrictWeight`: the level-`n` products converge to `xiProd`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

variable {V : Type*} (Gs : ℕ → Set V) (Y : ℕ → ℕ → V)

/-- `Ξ_A`, Paper (2.12): the realised addresses `ξ` with `X_ζ ∉ A` for all `ζ ≤ ξ`. -/
def xiBefore (A : Set V) : Set (ℕ →₀ ℕ) :=
  {a | Realized Gs Y a ∧ ∀ c, Realized Gs Y c → toLex c ≤ toLex a → Yxi Gs Y c ∉ A}

/-- `a = τ_A`, Paper (2.13): `a` is the first element of `Ξ` at which the walk is in `A`. -/
def IsFirstHit (A : Set V) (a : ℕ →₀ ℕ) : Prop :=
  Realized Gs Y a ∧ Yxi Gs Y a ∈ A ∧ ∀ c, Realized Gs Y c → toLex c < toLex a → Yxi Gs Y c ∉ A

/-- `X_{τ_A}`, with a junk value if `A` is not hit. -/
noncomputable def xiHit (A : Set V) : V :=
  if h : ∃ a, IsFirstHit Gs Y A a then Yxi Gs Y h.choose else Yxi Gs Y 0

/-- `∏_{ξ ∈ Ξ_A} d(X_ξ)`: the infimum of the finite subproducts (for `0 ≤ d ≤ 1` these decrease). -/
noncomputable def xiProd (A : Set V) (d : V → ℝ) : ℝ :=
  ⨅ F : {F : Finset (ℕ →₀ ℕ) // (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A}, ∏ a ∈ F.1, d (Yxi Gs Y a)

/-- `∑_{ξ ∈ Ξ_A} f(X_ξ)`. -/
noncomputable def xiSum (A : Set V) (f : V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : xiBefore Gs Y A, f (Yxi Gs Y a)

/-- The weight `d` on `S` and `1` off `S`. -/
noncomputable def restrictWeight (S : Set V) (d : V → ℝ) (v : V) : ℝ := if v ∈ S then d v else 1

lemma restrictWeight_nonneg {S : Set V} {d : V → ℝ} (h : ∀ v, 0 ≤ d v) (v : V) :
    0 ≤ restrictWeight S d v := by
  unfold restrictWeight
  split_ifs
  exacts [h v, zero_le_one]

lemma restrictWeight_le_one {S : Set V} {d : V → ℝ} (h : ∀ v, d v ≤ 1) (v : V) :
    restrictWeight S d v ≤ 1 := by
  unfold restrictWeight
  split_ifs
  exacts [h v, le_rfl]

variable {Gs Y}

lemma xiBefore_mono {A B : Set V} (h : A ⊆ B) : xiBefore Gs Y B ⊆ xiBefore Gs Y A :=
  fun _ ha => ⟨ha.1, fun c hc hle hm => ha.2 c hc hle (h hm)⟩

/-- `Ξ_A` is an initial segment. -/
lemma xiBefore_of_le {A : Set V} {a c : ℕ →₀ ℕ} (ha : a ∈ xiBefore Gs Y A) (hc : Realized Gs Y c)
    (hle : toLex c ≤ toLex a) : c ∈ xiBefore Gs Y A :=
  ⟨hc, fun e he hec => ha.2 e he (hec.trans hle)⟩

/-- `Ξ_{∪ Aᵢ} = ∩ Ξ_{Aᵢ}` on realised addresses, Paper proof of Lemma 2.20. -/
lemma mem_xiBefore_iUnion {ι : Type*} {A : ι → Set V} {a : ℕ →₀ ℕ} (ha : Realized Gs Y a) :
    a ∈ xiBefore Gs Y (⋃ i, A i) ↔ ∀ i, a ∈ xiBefore Gs Y (A i) := by
  simp only [xiBefore, mem_ofPred_eq, mem_iUnion, not_exists]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1, fun c hc hle => h2 c hc hle i⟩
  · intro h
    exact ⟨ha, fun c hc hle i => (h i).2 c hc hle⟩

lemma IsFirstHit.eq {A : Set V} {a a' : ℕ →₀ ℕ} (h : IsFirstHit Gs Y A a) (h' : IsFirstHit Gs Y A a') :
    a = a' := by
  rcases lt_trichotomy (toLex a) (toLex a') with hlt | heq | hlt
  · exact absurd h.2.1 (h'.2.2 a h.1 hlt)
  · exact toLex.injective heq
  · exact absurd h'.2.1 (h.2.2 a' h'.1 hlt)

lemma IsFirstHit.xiHit_eq {A : Set V} {a : ℕ →₀ ℕ} (h : IsFirstHit Gs Y A a) :
    xiHit Gs Y A = Yxi Gs Y a := by
  have hex : ∃ a, IsFirstHit Gs Y A a := ⟨a, h⟩
  rw [xiHit, dif_pos hex, hex.choose_spec.eq h]

/-- If `η = τ_A`, then `Ξ_A` is the set of realised `ξ < η`, Paper Notation 2.6. -/
lemma IsFirstHit.mem_xiBefore_iff {A : Set V} {η a : ℕ →₀ ℕ} (h : IsFirstHit Gs Y A η) :
    a ∈ xiBefore Gs Y A ↔ Realized Gs Y a ∧ toLex a < toLex η := by
  constructor
  · rintro ⟨ha, hall⟩
    refine ⟨ha, lt_of_not_ge fun hle => hall η h.1 hle h.2.1⟩
  · rintro ⟨ha, hlt⟩
    exact ⟨ha, fun c hc hle => h.2.2 c hc (lt_of_le_of_lt hle hlt)⟩

/-- The visits to `Gₙ` before `τ_A`, by their level-`n` addresses. -/
noncomputable def levelVisits (Gs : ℕ → Set V) (Y : ℕ → ℕ → V) (A : Set V) (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.range (hitIndex A (Y n))).filter fun j => Y n j ∈ Gs n).image (addr Gs Y n)

lemma survives_iff_lt_hitIndex {A : Set V} {p : ℕ → V} (hhit : hitTime A p ≠ ⊤) {j : ℕ} :
    survives A j p ↔ j < hitIndex A p := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hhit
  have hn' := hn.symm
  obtain ⟨hmem, hlt⟩ := hitTime_eq_coe_iff.mp hn'
  rw [hitIndex_eq_of_eq hn']
  constructor
  · intro hs
    by_contra hge
    exact hs n (not_lt.mp hge) hmem
  · intro hj i hi
    exact hlt i (lt_of_le_of_lt hi hj)

section Consistent

variable (h : Consistent Gs Y) (hG : Monotone Gs)
include h

include hG in
/-- For `A ⊆ Gₙ`, whether the class of `(n, j)` lies in `Ξ_A` can be read off the level-`n` path, Setup 2.5.A (F1). -/
lemma addr_mem_xiBefore_iff {A : Set V} {n : ℕ} (hA : A ⊆ Gs n) {j : ℕ} :
    addr Gs Y n j ∈ xiBefore Gs Y A ↔ survives A j (Y n) := by
  constructor
  · rintro ⟨-, hall⟩ i hi
    have := hall (addr Gs Y n i) (realized_addr Gs Y n i) (addr_le_addr_iff Gs Y |>.2 hi)
    rwa [h.Yxi_addr] at this
  · intro hs
    refine ⟨realized_addr Gs Y n j, fun c hc hle hmem => ?_⟩
    obtain ⟨i, rfl⟩ := h.exists_addr_eq_of_mem Gs Y hG hc (hA hmem)
    rw [h.Yxi_addr] at hmem
    exact hs i ((addr_le_addr_iff Gs Y).1 hle) hmem

include hG in
/-- The first hit of `A ⊆ Gₙ` by the level-`n` path gives `τ_A`, Paper Notation 2.6. -/
lemma isFirstHit_addr_hitIndex {A : Set V} {n : ℕ} (hA : A ⊆ Gs n) (hhit : hitTime A (Y n) ≠ ⊤) :
    IsFirstHit Gs Y A (addr Gs Y n (hitIndex A (Y n))) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hhit
  have hm' := hm.symm
  obtain ⟨hmem, hlt⟩ := hitTime_eq_coe_iff.mp hm'
  rw [hitIndex_eq_of_eq hm']
  refine ⟨realized_addr Gs Y n m, by rw [h.Yxi_addr]; exact hmem, fun c hc hle hc' => ?_⟩
  obtain ⟨i, rfl⟩ := h.exists_addr_eq_of_mem Gs Y hG hc (hA hc')
  rw [h.Yxi_addr] at hc'
  exact hlt i ((addr_lt_addr_iff Gs Y).1 hle) hc'

include hG in
lemma xiHit_eq_hitVertex {A : Set V} {n : ℕ} (hA : A ⊆ Gs n) (hhit : hitTime A (Y n) ≠ ⊤) :
    xiHit Gs Y A = hitVertex A (Y n) := by
  rw [(isFirstHit_addr_hitIndex h hG hA hhit).xiHit_eq, h.Yxi_addr]
  rfl

include hG in
lemma mem_levelVisits_iff {A : Set V} {n : ℕ} (hA : A ⊆ Gs n) (hhit : hitTime A (Y n) ≠ ⊤)
    {a : ℕ →₀ ℕ} : a ∈ levelVisits Gs Y A n ↔ a ∈ xiBefore Gs Y A ∧ Yxi Gs Y a ∈ Gs n := by
  simp only [levelVisits, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hjG⟩, rfl⟩
    refine ⟨(addr_mem_xiBefore_iff h hG hA).2 ((survives_iff_lt_hitIndex hhit).2 hj), ?_⟩
    rwa [h.Yxi_addr]
  · rintro ⟨ha, haG⟩
    obtain ⟨j, rfl⟩ := h.exists_addr_eq_of_mem Gs Y hG ha.1 haG
    rw [h.Yxi_addr] at haG
    exact ⟨j, ⟨(survives_iff_lt_hitIndex hhit).1 ((addr_mem_xiBefore_iff h hG hA).1 ha), haG⟩, rfl⟩

/-- The level-`n` product with weight `d` on `Gₙ` is the product of `d` over the visits to `Gₙ` before `τ_A`. -/
lemma killProd_restrictWeight_eq (A : Set V) (n : ℕ) (d : V → ℝ) :
    killProd A (restrictWeight (Gs n) d) (Y n) = ∏ a ∈ levelVisits Gs Y A n, d (Yxi Gs Y a) := by
  rw [levelVisits, Finset.prod_image (fun _ _ _ _ he => addr_injective Gs Y n he), Finset.prod_filter,
    killProd]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h.Yxi_addr, restrictWeight]

end Consistent

lemma prod_le_prod_of_subset_of_mem_unit {ι : Type*} {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.prod_sdiff hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => h0 _)
    (Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _)

/-- A product over an exhausting increasing sequence of finite subsets of `Ξ_A` converges to `xiProd`. -/
lemma tendsto_prod_xiProd {A : Set V} {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) (h1 : ∀ v, d v ≤ 1)
    {F : ℕ → Finset (ℕ →₀ ℕ)} (hF : Monotone F) (hsub : ∀ n, (↑(F n) : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A)
    (hcov : ∀ a ∈ xiBefore Gs Y A, ∃ n, a ∈ F n) :
    Tendsto (fun n => ∏ a ∈ F n, d (Yxi Gs Y a)) atTop (𝓝 (xiProd Gs Y A d)) := by
  have hanti : Antitone fun n => ∏ a ∈ F n, d (Yxi Gs Y a) := fun m n hmn =>
    prod_le_prod_of_subset_of_mem_unit (hF hmn) (fun _ => h0 _) (fun _ => h1 _)
  have hbdd : BddBelow (range fun n => ∏ a ∈ F n, d (Yxi Gs Y a)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Finset.prod_nonneg fun _ _ => h0 _⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hbddF : BddBelow (range fun F : {F : Finset (ℕ →₀ ℕ) //
      (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A} => ∏ a ∈ F.1, d (Yxi Gs Y a)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Finset.prod_nonneg fun _ _ => h0 _⟩
  have : Nonempty {F : Finset (ℕ →₀ ℕ) // (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A} :=
    ⟨⟨∅, by simp⟩⟩
  have heq : ⨅ n, ∏ a ∈ F n, d (Yxi Gs Y a) = xiProd Gs Y A d := by
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun E => ?_
      obtain ⟨n, hn⟩ : ∃ n, E.1 ⊆ F n := by
        have : ∀ a ∈ E.1, ∃ n, a ∈ F n := fun a ha => hcov a (E.2 (Finset.mem_coe.mpr ha))
        choose! g hg using this
        refine ⟨E.1.sup g, fun a ha => hF (Finset.le_sup ha) (hg a ha)⟩
      refine (ciInf_le hbdd n).trans ?_
      exact prod_le_prod_of_subset_of_mem_unit hn (fun _ => h0 _) (fun _ => h1 _)
    · exact le_ciInf fun n => ciInf_le hbddF ⟨F n, hsub n⟩
  rwa [heq] at hlim

section Limit

variable (h : Consistent Gs Y) (hG : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n)
include h hG hcov

/-- **The level products converge to the product over `Ξ_A`**, for `A` contained in all `Gₙ`, `n ≥ N`, and hit at each
level. -/
theorem tendsto_killProd_restrictWeight {A : Set V} {N : ℕ} (hA : A ⊆ Gs N)
    (hhit : ∀ n, N ≤ n → hitTime A (Y n) ≠ ⊤) {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) (h1 : ∀ v, d v ≤ 1) :
    Tendsto (fun n => killProd A (restrictWeight (Gs n) d) (Y n)) atTop (𝓝 (xiProd Gs Y A d)) := by
  rw [← tendsto_add_atTop_iff_nat N]
  have hAn : ∀ n, A ⊆ Gs (n + N) := fun n => hA.trans (hG (Nat.le_add_left N n))
  have hhit' : ∀ n, hitTime A (Y (n + N)) ≠ ⊤ := fun n => hhit _ (Nat.le_add_left N n)
  simp_rw [killProd_restrictWeight_eq h A]
  refine tendsto_prod_xiProd h0 h1 ?_ ?_ ?_
  · refine monotone_nat_of_le_succ fun n a ha => ?_
    rw [mem_levelVisits_iff h hG (hAn n) (hhit' n)] at ha
    rw [mem_levelVisits_iff h hG (hAn (n + 1)) (hhit' (n + 1))]
    exact ⟨ha.1, hG (by omega) ha.2⟩
  · intro n a ha
    exact ((mem_levelVisits_iff h hG (hAn n) (hhit' n)).1 (Finset.mem_coe.mp ha)).1
  · intro a ha
    obtain ⟨m, hm⟩ := hcov (Yxi Gs Y a)
    exact ⟨m, (mem_levelVisits_iff h hG (hAn m) (hhit' m)).2 ⟨ha, hG (Nat.le_add_right m N) hm⟩⟩

end Limit

end ParameterizedWalk
