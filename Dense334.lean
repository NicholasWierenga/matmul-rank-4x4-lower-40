module

public import Uniform334

@[expose] public section

/-! Generic columns and dense sets of normalizations. The predicates
are formulated without any topology on the field. -/
namespace Rank334
open MMRank Matrix Module Rank344 MvPolynomial
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def Dense (P' : P K → Prop) : Prop :=
  ∀ p : MvPolynomial (Fin 3) K, p ≠ 0 → ∃ x : P K, P' x ∧ eval x p ≠ 0

def OpenSet (P' : P K → Prop) : Prop :=
  ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ x : P K, eval x p ≠ 0 → P' x

variable {A B : P K → Prop}

theorem Dense.exists (h : Dense A) : ∃ x, A x := by
  obtain ⟨x,hx,_⟩ := h 1 one_ne_zero
  exact ⟨x,hx⟩

theorem Dense.of_imp (h : Dense A) (imp : ∀ x, A x → B x) : Dense B := by
  intro p hp
  obtain ⟨x,hx,he⟩ := h p hp
  exact ⟨x,imp x hx,he⟩

theorem Dense.cases (h : Dense (fun x => A x ∨ B x)) : Dense A ∨ Dense B := by
  by_contra! bad
  unfold Dense at bad
  push Not at bad
  obtain ⟨⟨p,pn,hp⟩,q,qn,hq⟩ := bad
  obtain ⟨x,hx,he⟩ := h (p*q) (mul_ne_zero pn qn)
  rw [map_mul] at he
  rcases hx with a|b
  · exact (mul_ne_zero_iff.mp he).1 (hp x a)
  exact (mul_ne_zero_iff.mp he).2 (hq x b)

theorem Dense.and_open (h : Dense A) (g : OpenSet B) : Dense (fun x => A x ∧ B x) := by
  intro q hq
  obtain ⟨p,hp,f⟩ := g
  obtain ⟨x,hx,he⟩ := h (p*q) (mul_ne_zero hp hq)
  rw [map_mul,mul_ne_zero_iff] at he
  exact ⟨x,⟨hx,f x he.1⟩,he.2⟩

theorem Dense.extend (h : Dense A) (p : MvPolynomial (Fin 3) K)
    (zero : ∀ x, A x → eval x p = 0) : ∀ y, eval y p = 0 := by
  by_cases z : p = 0
  · simp [z]
  obtain ⟨x,hx,he⟩ := h p z
  exact (he (zero x hx)).elim

variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom) (f : LastFrame a t)

set_option maxHeartbeats 600000 in
theorem good_open : OpenSet (GoodPlane a t f) := by
  classical
  have aux (r : I × I) : ∃ g : P K, g ≠ 0 ∧
      (a.V r.1 *ᵥ f.y 0) ⬝ᵥ g = 0 ∧ (a.V r.2 *ᵥ f.y 0) ⬝ᵥ g = 0 := by
    let T := (dotProductBilin K K (a.V r.1 *ᵥ f.y 0)).prod
      (dotProductBilin K K (a.V r.2 *ᵥ f.y 0))
    have hn : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod])
    obtain ⟨g,h,gn⟩ := T.ker.ne_bot_iff.mp hn
    exact ⟨g,gn,congrArg Prod.fst (LinearMap.mem_ker.mp h),congrArg Prod.snd (LinearMap.mem_ker.mp h)⟩
  choose g gn h1 h2 using aux
  let p (r : I × I) := ∑ j, X j * C (g r j)
  have ev (r : I × I) (x : P K) : eval x (p r) = x ⬝ᵥ g r := by simp [p,dotProduct]
  have pn (r : I × I) : p r ≠ 0 := by
    intro z
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (gn r)
    have e := ev r x
    rw [z,map_zero,hx] at e
    exact zero_ne_one e
  obtain ⟨q,qn,hq⟩ := polynomial_open_finset p pn
  refine ⟨q,qn,?_⟩
  intro x h i j
  exact ⟨g (i,j),h1 (i,j),h2 (i,j),by rw [← ev (i,j) x]; exact hq x h (i,j)⟩

theorem dense_window [IsAlgClosed K] (hr : Fintype.card I = 26) :
    Dense (fun η : P K => ∃ u : I → Kˣ, Window (a.rescale u) η) := by
  classical
  intro p hp
  let F := fun i => (a.V i).mulVecLin.range
  obtain ⟨q,hq,good⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : Matrix (Fin 3) (Fin 3) K)) F
  have hn := nonzero a hr
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => q) (fun _ => hq)
  obtain ⟨y,hy⟩ := exists_eval_all_ne_zero (fun _ : Unit => g*p) (fun _ => mul_ne_zero hg hp)
  have ev := hy ()
  rw [map_mul,mul_ne_zero_iff] at ev
  obtain ⟨hη,hgen,ha,hb,hfull,he⟩ := hcol y ev.1
  have hreg : Regular a y := by
    intro i hi x
    have h := good y (he ()) i () (by rw [one_mulVec]; exact hi) x
    rw [one_mulVec] at h
    exact LinearMap.mem_range.mp h
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn y hη hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let scale := fun i => ((u i)⁻¹ : Kˣ).val
  have hn0 : ∀ i, scale i ≠ 0 := fun _ => Units.ne_zero _
  have n : Normal (a.rescale u) y :=
    ⟨hη,(matrixColumnGeneric_smul_iff a.U scale hn0 y).mpr hgen,h1,hnz⟩
  obtain ⟨dz,zt,dl,de,_⟩ := sharpened (a.rescale u) y hr n
  have et := strict (a.rescale u) y hr n hreg
  exact ⟨y,⟨u,⟨n,hreg,hr,dz,by omega,zt,dl,de,et⟩⟩,ev.2⟩

end
end Rank334

#print axioms Rank334.dense_window
#print axioms Rank334.good_open
