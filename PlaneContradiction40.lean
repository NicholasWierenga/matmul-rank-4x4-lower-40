module

public import PlaneSupported40

@[expose] public section

/-! The invariant two-space cannot give a nonzero column. Every product can therefore be moved to the six-dimensional box, violating the rank count. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

namespace Coupled
variable [IsAlgClosed K] (P : Coupled a η S v D f g r s)

theorem vanishing (G : (I → K) →ₗ[K] V K) (hD : P.join.range.map (readProduct a η G) ≤ D)
    (z : I → K) (hz : z ∈ P.N) : G z = 0 := by
  let U := P.N.map (readProduct a η G)
  let R : Maps K →ₗ[K] V K := LinearMap.applyₗ r
  have cap : finrank K U ≤ 1 := by
    have le : U ≤ D ⊓ R.ker := by
      rintro _ ⟨w,hw,rfl⟩
      refine ⟨hD ⟨w,hw.1,rfl⟩,?_⟩
      change G (words a η r * w) = 0
      rw [show words a η r * w = 0 from hw.2,map_zero]
    have lower : 2 ≤ finrank K (D.map R) := by
      rw [← LinearMap.range_domRestrict]
      exact P.sys.fields.high P.hf _ P.left.rn P.left.fr
    exact (Submodule.finrank_mono le).trans
      ((show ∀ i j k : ℕ, 2 ≤ i → i+j=k → k=3 → j≤1 by omega) _ _ _
        lower (count_kernel R D) P.sys.fields.dim)
  obtain ⟨e,he⟩ := unit_row P.sys.jump.window.prep
  let E : Maps K →ₗ[K] V K := LinearMap.applyₗ e
  have sub : (readProduct a η G z).range ≤ U.map E := by
    rintro _ ⟨u,rfl⟩
    refine ⟨_,⟨_,P.invariant z hz u,rfl⟩,?_⟩
    change G (words a η e * (words a η u * z)) = G (words a η u * z)
    rw [he,one_mul]
  have low := (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans cap)
  have eq := DFunLike.congr_fun (P.sys.high_rank _ (hD ⟨_,hz.1,rfl⟩) low) e
  change G (words a η e * z) = 0 at eq
  rwa [he,one_mul] at eq

omit [IsAlgClosed K] in
theorem disjoint : P.I₀ ⊓ P.N = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have zero : words a η r * z = 0 := hz.2.2
  obtain ⟨y,_,eq⟩ := hz.1
  change words a η r * y = z at eq
  change z = 0
  funext i
  by_cases h : words a η r i = 0
  · rw [← eq,Pi.mul_apply,h,zero_mul];rfl
  exact (mul_eq_zero.mp (congrFun zero i)).resolve_left h

include P in
theorem impossible : False := by
  let Q := (B0 a η).mkQ
  let L := P.I₀ ⊔ P.N
  have big : 7 ≤ finrank K P.I₀ :=
    (show ∀ x y z : ℕ, x+y=z → y=2 → z=9 → 7≤x by omega) _ _ _
      (count_kernel (mult a η r) P.join.range) P.spans.2 P.nine
  have high : 9 ≤ finrank K L := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P.I₀ P.N
    rw [P.disjoint,finrank_bot,add_zero,P.spans.2] at h
    exact (Nat.add_le_add_right big 2).trans_eq h.symm
  have sub : L.map Q ≤ P.pairCode.range := by
    unfold L
    rw [Submodule.map_sup]
    apply sup_le _ P.spans.1.le
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact P.proj_in z hz r
  have cap := (Submodule.finrank_mono sub).trans_eq P.space_size
  have base : L ⊓ Q.ker ≤ B0 a η := by unfold Q;rw [Submodule.ker_mkQ];exact inf_le_right
  have low : finrank K ↥(L ⊓ Q.ker : Submodule K (I → K)) ≤ 6 := by
    apply P.bound _ base
    intro z hz b
    obtain ⟨G,hG,hD⟩ := P.reader b
    rw [← hG _ (base hz)]
    obtain ⟨w,hw,x,hx,e⟩ := Submodule.mem_sup.mp hz.1
    obtain ⟨y,hy,h⟩ := hw
    rw [← e,map_add,P.vanishing G hD _ hx,add_zero,← h]
    exact ⟨⟨_,hD ⟨y,hy,rfl⟩⟩,rfl⟩
  exact (by decide : ¬(9:ℕ) ≤ 8) (high.trans ((count_kernel Q L).ge.trans (Nat.add_le_add cap low)))

end Coupled

theorem FixedJump.impossible [IsAlgClosed K] (A : FixedJump a η S v D) : False := by
  obtain ⟨_,_,_,_,⟨P⟩⟩ := A.couple
  exact P.impossible

end
end Length39.Four
