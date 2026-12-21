module

public import Mix334

@[expose] public section

/-! A pure second-conductor row forces dependence of three
columns. The resulting cubic identities extend to all arguments. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem cross_extend [Infinite K] (x y u v : P K)
    (h : ∀ c : K, c ≠ 0 → (x + c • y) ⨯₃ (u + c • v) = 0) : x ⨯₃ u = 0 := by
  let p (x y : P K) (j : Fin 3) : Polynomial K :=
    Polynomial.C (x j) + Polynomial.X * Polynomial.C (y j)
  let q := p x y ⨯₃ p u v
  have ev (j : Fin 3) (c : K) : (q j).eval c = ((x + c • y) ⨯₃ (u + c • v)) j := by
    fin_cases j <;> simp [q,cross_apply,p] <;> ring
  funext j
  have zero : q j = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0 : K)).infinite_compl.mono ?_
    intro c hc
    change (q j).eval c = _
    rw [ev,h c hc,Polynomial.eval_zero];rfl
  have z := ev j 0
  simpa [zero] using z.symm

theorem triple_zero (g x y z : P K) (gn : g ≠ 0)
    (hx : g ⬝ᵥ x = 0) (hy : g ⬝ᵥ y = 0) (hz : g ⬝ᵥ z = 0) :
    (x ⨯₃ y) ⬝ᵥ z = 0 := by
  have e : g ⨯₃ (x ⨯₃ y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul',hy,dotProduct_comm x,hx,zero_smul,zero_smul,sub_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (wedge_mem g _ gn e)
  rw [← hc,smul_dotProduct,hz,smul_zero]

open MvPolynomial in
theorem dense_triple {A : P K → Prop} (h : Dense A) (B C : End3 K)
    (zero : ∀ y, A y → (y ⨯₃ B y) ⬝ᵥ C y = 0) :
    ∀ y, (y ⨯₃ B y) ⬝ᵥ C y = 0 := by
  let p := fun j : Fin 3 => pol3 ((LinearMap.proj j).comp B)
  let q := fun j : Fin 3 => pol3 ((LinearMap.proj j).comp C)
  let F := (X ⨯₃ p) ⬝ᵥ q
  have ev (y : P K) : eval y F = (y ⨯₃ B y) ⬝ᵥ C y := by
    simp [F,cross_apply,p,q,vec3_dotProduct,pol3_eval,add_assoc]
    rfl
  intro y
  rw [← ev]
  exact h.extend F (fun x hx => (ev x).trans (zero x hx)) y

theorem triple_mix [IsAlgClosed K] (a : Alg K I) (L : PencilSpace K)
    (h : Dense (Chosen a L 3)) (D : Col K) (hd : D ∈ L.space)
    (i j : I) (x z : P K) :
    ∀ y, (y ⨯₃ mix a i x D y) ⬝ᵥ mix a j z D y = 0 := by
  apply dense_triple h
  intro y hy
  obtain ⟨g,gn,gy,all⟩ := mix_row a L D hd y hy
  exact triple_zero g _ _ _ gn gy (all i x) (all j z)

end
end Rank334

#print axioms Rank334.triple_mix
