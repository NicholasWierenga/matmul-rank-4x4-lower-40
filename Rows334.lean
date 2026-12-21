module

public import Skew334
public import Image334

@[expose] public section

/-! For a rank-two second coefficient, the kernel of each full
pencil restriction is orthogonal to all columns of the first
coefficient. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem plane_not_zero (L : Submodule K (P K)) (dim : finrank K L = 2) (y : P K)
    (yn : y ∉ L) (g : P K) (gn : g ≠ 0) (gy : g ⬝ᵥ y = 0) :
    ∃ x ∈ L, g ⬝ᵥ x ≠ 0 := by
  by_contra! h
  have top : L ⊔ Submodule.span K {y} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton yn,dim]
    simp [P]
  have sub : L ⊔ Submodule.span K {y} ≤ (dotProductBilin K K g).ker :=
    sup_le (fun _ hx => h _ hx) ((Submodule.span_singleton_le_iff_mem _ _).mpr gy)
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ gn
  have z : g ⬝ᵥ x = 0 := sub (by rw [top];exact Submodule.mem_top)
  rw [dotProduct_comm,hx] at z
  exact one_ne_zero z

variable (a : Alg K I) (L : PencilSpace K) [IsAlgClosed K]

theorem ker_orth (h : Dense (Chosen a L 3)) (D : Col K) (hd : D ∈ L.space)
    (i : I) (d : finrank K (rowMap D (a.V i)).range = 2) :
    (rowMap D (a.V i)).ker ≤ coordinateOrthogonal (a.U i).mulVecLin.range := by
  let R := rowMap D (a.V i)
  have hh := h.and_open (regular_open a D)
  intro v hv
  let f := (dotProductBilin K K v).comp (a.U i).mulVecLin
  have vanish : ∀ η : P K, Chosen a L 3 η →
      (∀ j, η ∈ (rowMap D (a.V j)).range → Function.Surjective (rowMap D (a.V j))) →
      f η = 0 := by
    intro η he good
    have out : η ∉ R.range := by
      intro hm
      have e : R.range = ⊤ := LinearMap.range_eq_top.mpr (good i hm)
      change finrank K R.range = 2 at d
      rw [e,finrank_top,show finrank K (P K) = 3 by simp [P]] at d
      omega
    obtain ⟨g,gn,gy,all⟩ := pure_at a L D hd η he
    obtain ⟨_,⟨x,rfl⟩,ne⟩ := plane_not_zero _ d η out g gn gy
    obtain ⟨k,hk⟩ := all i
    have kn : k ≠ 0 := by
      intro z
      exact ne ((hk x).trans (by rw [z,zero_mul]))
    have eq := hk v
    rw [LinearMap.mem_ker.mp hv,dotProduct_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left kn
  rintro _ ⟨x,rfl⟩
  change (a.U i *ᵥ x) ⬝ᵥ v = 0
  rw [dotProduct_comm]
  have e := hh.extend (pol3 f) (fun y hy => (pol3_eval f y).trans (vanish y hy.1 hy.2)) x
  rw [pol3_eval] at e
  exact e

theorem first_cap (h : Dense (Chosen a L 3)) (i : I) (d : (a.V i).rank = 2) :
    (a.U i).rank ≤ 2 := by
  obtain ⟨D,hd,_,df,_⟩ := full_pair L (a.V i)
  have r : finrank K (rowMap D (a.V i)).range = 2 := by rw [df]; exact d
  have bound := Submodule.finrank_mono (ker_orth a L h D hd i r)
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at bound
  have dr := (rowMap D (a.V i)).finrank_range_add_finrank_ker
  rw [r,show finrank K (P K) = 3 by simp [P]] at dr
  change finrank K (a.U i).mulVecLin.range ≤ 2
  omega

end
end Rank334

#print axioms Rank334.first_cap
