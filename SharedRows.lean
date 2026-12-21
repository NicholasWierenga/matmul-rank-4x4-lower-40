module

public import Occupied

@[expose] public section

/-! If the projected spaces are restrictions of a fixed space,
any row on a common center inherits a common annihilator. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

def restrict (f : V K) : Maps K →ₗ[K] (coordinateHyperplane f →ₗ[K] V K) where
  toFun T := T.domRestrict (coordinateHyperplane f)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def Settled (a : Square K I) (η : V K) (S : Set (V K)) (D : Submodule K (Maps K)) : Prop :=
  ∀ f ∈ S, D.map (restrict f) = projectedMaps a η f

abbrev rowQ (a : Square K I) (η f : V K) := Tests.Q (projectedMaps a η f)

theorem Settled.shared (fixed : Settled a η S D) (hf : f ∈ S) (hg : g ∈ S)
    (fr : f ⬝ᵥ r = 0) (gr : g ⬝ᵥ r = 0)
    {x : V K} (hx : x ∈ (rowQ a η f ⟨r,fr⟩).ker)
    {z : I → K} (hz : z ∈ atZ a η g) : x ᵥ* block a η z r = 0 := by
  apply blocked_matrix
  intro y
  obtain ⟨F,hF,e⟩ := (fixed g hg).ge (projected_in hz y)
  have sub : restrict f F ∈ projectedMaps a η f := (fixed f hf).le ⟨F,hF,rfl⟩
  have vanish : F r ⬝ᵥ x = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨_,sub⟩
  have eq : F r = block a η z r *ᵥ y := DFunLike.congr_fun e ⟨r,gr⟩
  rw [← eq]
  exact vanish

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem high_on (hr : Fintype.card I = 38) (fixed : Settled a η S D) (hf : f ∈ S)
    (rn : r ≠ 0) (fr : f ⬝ᵥ r = 0) :
    finrank K (rowQ a η f ⟨r,fr⟩).ker ≤ 1 := by
  obtain ⟨p,_,pn,_,_,live,_,pf,_⟩ := two_units A.window hr hf
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  obtain ⟨g,hg,out,gr,gp⟩ := second_center A.window hf r p rn pn fr fp
  let L := (rowQ a η f ⟨r,fr⟩).ker
  let N := atZ a η f ⊔ atZ a η g
  have prod (w : V K) (fw : f ⬝ᵥ w = 0) (gw : g ⬝ᵥ w = 0) :
      ∀ z ∈ N, words a η w * z ∈ B0 a η := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add]
    exact Submodule.add_mem _ ((atZ_iff _ _ _ _).mp hx w fw) ((atZ_iff _ _ _ _).mp hy w gw)
  have kill (z : I → K) (hz : z ∈ N) (x : V K) (hx : x ∈ L) :
      x ᵥ* block a η z r = 0 := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,LinearMap.add_apply,vecMul_add,
      fixed.shared hf hf fr fr hx hu,fixed.shared hf hg fr gr hx hw,add_zero]
  have cap := occupied A.window.prep N rn live (prod _ fr gr) (prod _ fp gp) L kill
  have size := pair_size (globalDefect a η) S 6 A.band.dim f hf g hg out
  rw [global_fibre,global_fibre,A.band.core] at size
  change finrank K N + 5 = 6+6 at size
  change finrank K L ≤ 1
  omega

end Setting
end
end High39.Last
