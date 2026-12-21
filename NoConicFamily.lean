module

public import GenericLine
public import CodeIntersection

@[expose] public section

/-! The second-conductor equality cannot give a family of conics
on a nonempty polynomial open set. This argument uses one-variable
polynomials and linear algebra in arbitrary characteristic. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)


def presentation : Prop :=
  ∃ t w : I → K, Function.Injective t ∧ (∀ i, w i ≠ 0) ∧
    onConic (points a η) t ∧ carries t w (rectB a η)

theorem two_size (i j : I) (x : V K) : finrank K (twoColumns a i j x) ≤ 2 := by
  have hi := up_one (⊥ : Submodule K (V K)) (a.V i *ᵥ x)
  rw [bot_sup_eq,finrank_bot] at hi
  exact (up_one _ _).trans (Nat.add_le_add_right hi 1)

theorem first_point [Infinite K] (g : MvPolynomial (Fin 4) K) (hg : g ≠ 0) :
    ∃ η, MvPolynomial.eval η g ≠ 0 ∧ initialSafe a η := by
  let F := fun p : I × I × Fin 4 => twoColumns a p.1 p.2.1 (Pi.single p.2.2 1)
  obtain ⟨x,hx,h⟩ := generic_avoid F g hg
  refine ⟨x,hx,?_⟩
  intro i j k he
  have eq : twoColumns a i j (Pi.single k 1) = ⊤ := h (i,j,k) he
  have cap := two_size a i j (Pi.single k 1)
  rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at cap
  omega

theorem second_point [Infinite K] (g : MvPolynomial (Fin 4) K) (hg : g ≠ 0) :
    ∃ θ, MvPolynomial.eval θ g ≠ 0 ∧ nextSafe a η θ ∧
      regularMatch a η θ ∧ regularLines a η θ := by
  classical
  let F := fun p : I × I × Fin 4 =>
    twoColumns a p.1 p.2.1 (Pi.single p.2.2 1) ⊔ Submodule.span K {η}
  let G := Sum.elim F (Sum.elim (matching a η) (lineTest a η))
  obtain ⟨y,hy,h⟩ := generic_avoid G g hg
  refine ⟨y,hy,?_,fun S hS => h (Sum.inr (Sum.inl S)) hS,fun i hi => h (Sum.inr (Sum.inr i)) hi⟩
  intro i j k he
  have eq : twoColumns a i j (Pi.single k 1) ⊔ Submodule.span K {η} = ⊤ :=
    h (Sum.inl (i,j,k)) he
  have cap := (up_one (twoColumns a i j (Pi.single k 1)) η).trans
    (Nat.add_le_add_right (two_size a i j (Pi.single k 1)) 1)
  rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at cap
  omega

theorem shared_sub (t : K) : sharedB a η θ ≤ rectB a (η+t • θ) := by
  rintro x ⟨⟨B,hB,hx⟩,⟨C,hC,hy⟩⟩
  have e : C = B := a.beta_injective (hy.trans hx.symm)
  subst C
  refine ⟨B,(mem_matricesInto _ _).mpr ?_,hx⟩
  intro v hv
  have h1 : η ⬝ᵥ v = 0 := (mem_matricesInto _ _).mp hB hv
  have h2 : θ ⬝ᵥ v = 0 := (mem_matricesInto _ _).mp hC hv
  change (η + t • θ) ⬝ᵥ v = 0
  rw [add_dotProduct,smul_dotProduct,h1,h2,smul_zero,add_zero]

theorem no_conic_family [IsAlgClosed K] (hr : Fintype.card I = 31)
    (g : MvPolynomial (Fin 4) K) (hg : g ≠ 0)
    (model : ∀ η, MvPolynomial.eval η g ≠ 0 →
      η ≠ 0 ∧ (∀ i, points a η i ≠ 0) ∧ separateMiddle a ∧ presentation a η) : False := by
  obtain ⟨x,hx,h1⟩ := first_point a g hg
  obtain ⟨y,hy,h2,det,lin⟩ := second_point a x g hg
  obtain ⟨xn,nz,sep,t,m,ht,hm,cu,hu⟩ := model _ hx
  obtain ⟨yn,_,_,s,_,hs,_,cv,_⟩ := model _ hy
  have dim := common_dim a x y xn yn
  have dist := common_separation a x y h1 h2 sep
  apply column_contradiction a x y hr det (triples_of_conic _ _ ht cu)
    (triples_of_conic _ _ hs cv) nz (varies a x y hr lin) _ (infinitely_good x y g hx)
  intro r h
  obtain ⟨_,_,_,z,w,hz,hw,cw,cz⟩ := model _ h
  exact relations_of_codes z t w m _ hr hz ht hw hm dim dist
    (fun _ hi => cz _ (shared_sub a x y r hi)) (fun _ hi => hu _ hi.1) _ _ cu cw

end
end Rank39

#print axioms Rank39.no_conic_family
