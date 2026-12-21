module

public import DeterminantRoot
public import InvariantRows
public import ExtendReading
public import NoCollapse

@[expose] public section

/-! A projective determinant root forces exactly the forbidden
collapse, excluding projected second dimension four. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)

def pencilMap (k : B.W) (x : V K) : V K →ₗ[K] End K (V K) :=
  let E := LinearEquiv.ofBijective F.D ⟨F.inv,LinearMap.injective_iff_surjective.mp F.inv⟩
  let L := E.symm.toLinearMap.comp ((mulVecBilin K K).flip x)
  { toFun := fun f => L.comp (block a η (B.lift f k))
    map_add' := by
      intro f g
      rw [map_add,LinearMap.add_apply,map_add,LinearMap.comp_add]
    map_smul' := by
      intro c f
      rw [map_smul,LinearMap.smul_apply,map_smul,LinearMap.comp_smul,RingHom.id_apply] }

theorem pencilMap_apply (k : B.W) (x f u : V K) :
    F.D (B.pencilMap k x f u) = block a η (B.lift f k) u *ᵥ x :=
  (LinearEquiv.ofBijective F.D ⟨F.inv,LinearMap.injective_iff_surjective.mp F.inv⟩).apply_symm_apply _

include B in
theorem impossible [IsAlgClosed K] (G : Window a η S 4) (hr : Fintype.card I = 38)
    (one : finrank K (fullZ a η) = 1) : False := by
  obtain ⟨L,inj,h⟩ := B.fixed_row G hr one
  let _ : Nontrivial B.W := Module.nontrivial_of_finrank_pos
    (by rw [B.dim];decide : 0 < finrank K B.W)
  obtain ⟨k,kn⟩ := exists_ne (0 : B.W)
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (show L k ≠ 0 from
    fun e => kn (inj (e.trans (map_zero _).symm)))
  let A := B.pencilMap k x
  obtain ⟨f,hf,fn,bad⟩ := mark_root B.P (by rw [B.p_dim];decide) A
  obtain ⟨u,un,hu,c,cu⟩ := eigen_on_hyperplane (A f) f bad
  have eq := B.pencilMap_apply k x f u
  change F.D (A f u) = _ at eq
  rw [cu,map_smul] at eq
  apply B.no_collapse G.prep one f hf fn u un hu
  intro s hs
  have zero : B.panel f u s k ⬝ᵥ x = 0 := by
    change (s ᵥ* block a η (B.lift f k) u) ⬝ᵥ x = 0
    rw [← dotProduct_mulVec,← eq,dotProduct_smul,hs,smul_zero]
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (B.extend_line L h f hf fn u un hu s hs)
  rw [← hd,LinearMap.smul_apply,smul_dotProduct,dotProduct_comm,hx,smul_eq_mul,mul_one] at zero
  rw [← hd,zero,zero_smul]

end Incidence
end
end Moving39
