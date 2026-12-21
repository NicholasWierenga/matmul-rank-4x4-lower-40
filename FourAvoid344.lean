module

public import FourColumns344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! A three-dimensional family of column directions cannot fill
the four-space. In particular a generic column is outside every
rank-at-most-two image in each fixed matrix pencil. -/
namespace Gen

theorem avoid_pair (x y u v : V K) :
    Gen (fun η => ∀ a b t : K, η ≠ a • (x - t • y) + b • (u - t • v)) := by
  let T : End K (V K) :=
    { toFun w := w 0 • x + w 1 • y + w 2 • u + w 3 • v
      map_add' := by intros;simp only [Pi.add_apply,add_smul];abel
      map_smul' := by intros;simp only [Pi.smul_apply,smul_eq_mul,smul_add,mul_smul,RingHom.id_apply] }
  have eq (a b t : K) : T ![a,-(a*t),b,-(b*t)] = a • (x-t • y) + b • (u-t • v) := by
    change a • x + -(a*t) • y + b • u + -(b*t) • v = _
    module
  by_cases top : T.range = ⊤
  · have inj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp top)
    let w (i : Fin 4) := (dotProductEquiv K (Fin 4)).symm
      ((LinearMap.proj i).comp T.leftInverse)
    have read (i : Fin 4) (z : V K) : w i ⬝ᵥ T z = z i := by
      have h : w i ⬝ᵥ T z = T.leftInverse (T z) i :=
        DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply
          ((LinearMap.proj i).comp T.leftInverse)) (T z)
      rwa [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)] at h
    apply (quad (w 0) (w 3) (w 1) (w 2)).mono
    intro η good a b t he
    rw [← eq] at he
    have bad := good (by
      rw [he,read,read,read,read]
      change a * -(b*t) = -(a*t)*b
      ring) (T ![1,0,0,1])
    rw [read,read,read,read] at bad
    change (1 : K) * 1 = 0 * 0 at bad
    simpa using bad
  apply (avoid T.range).mono
  intro η h a b t he
  exact top (h ⟨_,(eq a b t).trans he.symm⟩)

theorem columns (A : M4 K) (L : Submodule K (V K)) (h : ∀ j, A *ᵥ Pi.single j 1 ∈ L) :
    A.mulVecLin.range ≤ L := by
  rintro _ ⟨x,rfl⟩
  have eq : x = ∑ j, x j • Pi.single j 1 := by funext j; simp [Pi.single_apply]
  rw [eq,map_sum]
  exact L.sum_mem fun j _ => by rw [map_smul];exact L.smul_mem _ (h j)

theorem pair_span (A : M4 K) (low : A.rank ≤ 2) :
    ∃ k l : Fin 4, A.mulVecLin.range ≤
      Submodule.span K {A *ᵥ Pi.single k 1} ⊔ Submodule.span K {A *ᵥ Pi.single l 1} := by
  let x := fun k : Fin 4 => A *ᵥ Pi.single k 1
  by_cases h : ∀ k, x k = 0
  · refine ⟨0,0,columns A _ ?_⟩
    intro j
    rw [show A *ᵥ Pi.single j 1 = 0 from h j];exact Submodule.zero_mem _
  obtain ⟨k,hk⟩ := not_forall.mp h
  by_cases s : ∀ l, x l ∈ Submodule.span K {x k}
  · exact ⟨k,k,(columns A _ s).trans le_sup_left⟩
  obtain ⟨l,hl⟩ := not_forall.mp s
  refine ⟨k,l,?_⟩
  have sub (j) : Submodule.span K {x j} ≤ A.mulVecLin.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨Pi.single j 1,rfl⟩
  apply (Submodule.eq_of_le_of_finrank_le (sup_le (sub k) (sub l)) ?_).ge
  rw [Submodule.finrank_sup_span_singleton hl,finrank_span_singleton hk]
  exact low

def Thin (W : I → M4 K) (η : V K) :=
  ∀ i j, ∀ t : K, (W i - t • W j).rank ≤ 2 → η ∉ (W i - t • W j).mulVecLin.range

theorem thin (W : I → M4 K) : Gen (Thin W) := by
  let Q := fun p : I × I × Fin 4 × Fin 4 =>
    avoid_pair (W p.1 *ᵥ Pi.single p.2.2.1 1) (W p.2.1 *ᵥ Pi.single p.2.2.1 1)
      (W p.1 *ᵥ Pi.single p.2.2.2 1) (W p.2.1 *ᵥ Pi.single p.2.2.2 1)
  apply (all Q).mono
  intro η good i j t low mem
  obtain ⟨k,l,h⟩ := pair_span _ low
  obtain ⟨_,m,_,n,eq⟩ := Submodule.mem_sup.mp (h mem)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp m
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp n
  rw [sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec] at eq
  exact good (i,j,k,l) a b t eq.symm

end Gen

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Gen.thin

