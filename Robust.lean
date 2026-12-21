module

public import Rank37

@[expose] public section

/-! The six-point construction simultaneously on many supports. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

def overlap (p : I → V K) : Prop :=
  ∀ φ ψ : V K →ₗ[K] K, φ ≠ 0 → ψ ≠ 0 → ∃ i, φ (p i) ≠ 0 ∧ ψ (p i) ≠ 0

theorem sub_basis (p : I → V K) (hit : overlap p) :
    ∃ e : V K ≃ₗ[K] V K, ∃ b : Fin 4 → I, ∀ i, e (Pi.single i 1) = p (b i) := by
  classical
  have full : Submodule.span K (Set.range (p)) = ⊤ := by
    by_contra h
    obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨φ,hφ,hs⟩ := Submodule.exists_le_ker_of_notMem hv
    have nz : φ ≠ 0 := fun he => hφ (by rw [he]; rfl)
    obtain ⟨i,hi,_⟩ := hit φ φ nz nz
    exact hi (hs (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨J,b,hi,hs,hl⟩ := exists_linearIndependent' K (p)
  let : Finite J := Finite.of_injective b hi
  let : Fintype J := Fintype.ofFinite J
  have card : Fintype.card (Fin 4) = Fintype.card J := by
    have h := finrank_span_eq_card hl
    rw [hs,full,finrank_top,Module.finrank_fintype_fun_eq_card] at h
    exact h
  let e := Fintype.equivOfCardEq card
  let p := p ∘ (b ∘ e)
  let T : V K →ₗ[K] V K := Fintype.linearCombination K p
  have hli : LinearIndependent K p := hl.comp e e.injective
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    funext i
    exact Fintype.linearIndependent_iff.mp hli x (by
      rw [← Fintype.linearCombination_apply]
      exact hx) i
  refine ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,
    b ∘ e,?_⟩
  intro i
  change Fintype.linearCombination K p (Pi.single i 1) = p i
  simp [Fintype.linearCombination_apply,Pi.single_apply]


omit [Fintype I] in
theorem sub_witness (p : I → V K) (hit : overlap p) (e : V K ≃ₗ[K] V K) :
    ∃ i j, witness (e.symm (p i)) (e.symm (p j)) := by
  classical
  let u : Fin 4 → V K →ₗ[K] K := fun k => (LinearMap.proj k).comp e.symm.toLinearMap
  have ev (k : Fin 4) (x : V K) : u k (e x) = x k := by simp [u]
  have h0 (k : Fin 4) : u k ≠ 0 := by
    intro h
    have := ev k (Pi.single k 1)
    simp [h] at this
  obtain ⟨i,hi,hi'⟩ := hit _ _ (h0 0) (h0 1)
  let x := e.symm (p i)
  let v := x 1 • u 2 - x 2 • u 1
  have hv : v ≠ 0 := by
    intro he
    have h := DFunLike.congr_fun he (e (Pi.single 2 1))
    apply hi'
    change x 1 = 0
    simpa [v,ev,Pi.single_apply] using h
  obtain ⟨j,hj,hj'⟩ := hit _ _ (h0 0) hv
  exact ⟨i,j,hi,hj,hj'⟩


variable (a : Square K I) (η : V K)

theorem intersect_after_deleting (hη : η ≠ 0)
    (nz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I = 37)
    (G : Set I) (hg : (Gᶜ : Set I).ncard ≤ 2) :
    overlap (fun i : G => pts a η i.val) := by
  classical
  intro φ ψ hφ hψ
  obtain ⟨hm,hm0⟩ := full_eval a η hη φ hφ
  obtain ⟨hn,hn0⟩ := full_eval a η hη ψ hψ
  let m := φ ∘ pts a η
  let n := ψ ∘ pts a η
  by_contra h
  let B := B0 a η
  let x := (LinearMap.mulLeft K m).comp (B.subtype.comp (LinearMap.fst K B B))
  let y := (LinearMap.mulLeft K n).comp (B.subtype.comp (LinearMap.snd K B B))
  let T := coordinateOrthogonal a.toCoefficients.gamma.range
  have sub (v : B × B) : (x+y) v ∈ T := by
    apply a.restricted_product_le_orthogonal (coordinateHyperplane η)
    exact Submodule.add_mem _ (Submodule.mul_mem_mul hm v.1.property)
      (Submodule.mul_mem_mul hn v.2.property)
  let g : (B × B) →ₗ[K] (↥Gᶜ → K) :=
    LinearMap.pi (fun i => (LinearMap.proj i.val).comp x)
  let f : (B × B) →ₗ[K] (T × (↥Gᶜ → K)) := ((x+y).codRestrict T sub).prod g
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨b,c⟩ hz
    have he : m*b.val + n*c.val = 0 := congrArg Subtype.val (congrArg Prod.fst hz)
    have hmb : m*b.val = 0 := by
      funext i
      by_cases hi : i ∈ G
      · by_cases h0 : m i = 0
        · simp [h0]
        have hv : n i = 0 := by_contra (fun hx => h ⟨⟨i,hi⟩,h0,hx⟩)
        simpa [hv] using congrFun he i
      · exact congrFun (congrArg Prod.snd hz) ⟨i,hi⟩
    rw [hmb,zero_add] at he
    exact Prod.ext (Subtype.ext ((nz _ hm _ b.property hmb).resolve_left hm0))
      (Subtype.ext ((nz _ hn _ c.property he).resolve_left hn0))
  have hdim : finrank K B = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have h := hyper_dim η hη
      omega
    rw [show B = B0 a η from rfl,B0,a.finrank_betaInto,Fintype.card_fin,hf]
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,hdim,Module.finrank_prod,show T = coordinateOrthogonal _ from rfl,
    finrank_coordinateOrthogonal,a.finrank_range_gamma,Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,hr] at le
  omega

def centerTest (e : V K ≃ₗ[K] V K) (x y : V K) : MvPolynomial (Fin 4) K :=
  let t := matrixVectorPolynomial (LinearMap.toMatrix' e.symm.toLinearMap)
  crossDet t (fun j => MvPolynomial.C (x j)) (fun j => MvPolynomial.C (y j)) *
    (∏ i, t i)

omit [Fintype I] in
theorem center_eval (e : V K ≃ₗ[K] V K) (x y f : V K) :
    MvPolynomial.eval f (centerTest e x y) =
      crossDet (e.symm f) x y * ∏ i, e.symm f i := by
  simp [centerTest,crossDet,crossA,crossB,matrixVectorPolynomial_eval,
    LinearMap.toMatrix'_mulVec,map_prod]

omit [Fintype I] in
theorem center_nonzero [Infinite K] (e : V K ≃ₗ[K] V K)
    (x y : V K) (h : witness x y) : centerTest e x y ≠ 0 := by
  obtain ⟨f,hf,hd,_⟩ := good_center (fun _ : Unit => ⊥) x y h
  intro hz
  have hv := center_eval e x y (e f)
  rw [hz,map_zero,LinearEquiv.symm_apply_apply] at hv
  exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr (fun _ _ => hf _)) hv.symm

def safe (p : I → V K) (J : Chart K) : Prop :=
  ∀ G : Set I, overlap (fun i : G => p i.val) →
    ∃ A ⊆ G, A.ncard ≤ 6 ∧ detects (fun i => J *ᵥ p i) A

theorem all_centers [Infinite K] {D : Type*} [Fintype D] (L : D → Submodule K (V K))
    (p : I → V K) :
    ∃ f : V K, f ≠ 0 ∧ (∀ i, L i ≠ ⊤ → f ∉ L i) ∧
      ∀ J : Chart K, ∀ R : Test K, J*R=1 → J *ᵥ f = 0 → safe p J := by
  classical
  let Good := {G : Set I // overlap (fun i : G => p i.val)}
  have basis (G : Good) := sub_basis _ G.property
  choose e b hb using basis
  have extra (G : Good) := sub_witness _ G.property (e G)
  choose i j h using extra
  let x := fun G : Good => (e G).symm (p (i G).val)
  let y := fun G : Good => (e G).symm (p (j G).val)
  obtain ⟨g,hg,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K))
    (Option.elim' (⊥ : Submodule K (V K)) L)
  obtain ⟨q,hq,he⟩ := polynomial_open_finset
    (fun G : Good => centerTest (e G) (x G) (y G))
    (fun G => center_nonzero _ _ _ (h G))
  obtain ⟨f,hf⟩ := exists_eval_all_ne_zero (fun _ : Unit => g*q) (fun _ => mul_ne_zero hg hq)
  have ht := hf ()
  rw [map_mul,mul_ne_zero_iff] at ht
  have avoid (k : Option D) (nk : Option.elim' (⊥ : Submodule K (V K)) L k ≠ ⊤) :
      f ∉ Option.elim' (⊥ : Submodule K (V K)) L k := by
    intro hm
    apply nk
    apply top_unique
    intro z _
    simpa only [one_mulVec] using good f ht.1 k () (by simpa only [one_mulVec] using hm) z
  refine ⟨f,by simpa using avoid none bot_ne_top,fun k => avoid (some k),?_⟩
  intro J R hR hk G hG
  let t : Good := ⟨G,hG⟩
  have test := he f ht.2 t
  rw [center_eval,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at test
  let idx := fun k => (b t k).val
  let B := insert (i t).val (insert (j t).val (Set.range idx))
  refine ⟨B,?_,?_,?_⟩
  · rintro l (rfl|rfl|⟨k,rfl⟩)
    · exact (i t).property
    · exact (j t).property
    · exact (b t k).property
  · have hle : (Set.range idx).ncard ≤ 4 := by
      rw [← Set.image_univ]
      apply (Set.ncard_image_le (s := Set.univ) (f := idx)).trans
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
    have h1 := Set.ncard_insert_le (j t).val (Set.range idx)
    have h2 := Set.ncard_insert_le (i t).val (insert (j t).val (Set.range idx))
    unfold B
    omega
  · exact projects_off_conic p J R hR (e t) idx (hb t) ((e t).symm f)
      (fun k => test.2 k (Finset.mem_univ _)) (by rw [LinearEquiv.apply_symm_apply,hk])
      _ _ test.1

end
end Rank38
