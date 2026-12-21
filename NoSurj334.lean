module

public import Skew334
public import Image334

@[expose] public section

/-! At z = 3 no second coefficient can have rank three. Surjectivity
would give two proportional nonzero alternating maps on the same
image plane. The corresponding pencil combination has too large
a kernel. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (a : Alg K I) (L : PencilSpace K)

omit [IsAlgClosed K] in
theorem kernel_bound (V : Matrix (Fin 3) (Fin 4) K) (D : Col K) (di : Function.Injective D) :
    finrank K (rowMap D V).ker ≤ finrank K V.mulVecLin.ker := by
  let G := (rowMap D V).ker
  have f : Function.Injective (D.domRestrict G) := by
    intro x y h
    exact Subtype.ext (di h)
  have sub : (D.domRestrict G).range ≤ V.mulVecLin.ker := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hi := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj f] at hi
  exact hi

theorem no_surj (hr : Fintype.card I = 26) (h : Dense (Chosen a L 3)) (i : I) :
    ¬ Function.Surjective (a.V i).mulVecLin := by
  intro sur
  let U := (a.U i).mulVecLin
  let V := a.V i
  have un : U ≠ 0 := by
    intro zero
    apply (nonzero a hr i).1
    ext r c
    have hx : a.U i *ᵥ Pi.single c 1 = 0 := DFunLike.congr_fun zero _
    simpa using congrFun hx r
  obtain ⟨D,hd,dn,df,E,he,en,ef⟩ := full_pair L V
  have ds : Function.Surjective (rowMap D V) := LinearMap.range_eq_top.mp
    (df.trans (LinearMap.range_eq_top.mpr sur))
  have es : Function.Surjective (rowMap E V) := LinearMap.range_eq_top.mp
    (ef.trans (LinearMap.range_eq_top.mpr sur))
  have same (A : Module.End K (P K)) (asur : Function.Surjective A) :
      (U.comp A).range = U.range := by
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr asur,Submodule.map_top]
  have nz : U.comp (rowMap D V) ≠ 0 := by
    intro zero
    have eq := same _ ds
    rw [zero,LinearMap.range_zero] at eq
    exact un (LinearMap.range_eq_bot.mp eq.symm)
  obtain ⟨rank,coeff⟩ := skew_same (U.comp (rowMap D V)) (U.comp (rowMap E V)) nz
    (forced_skew a L h D hd i ds) (forced_skew a L h E he i es)
    (by rw [same _ ds,same _ es])
  rw [same _ ds] at rank
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp coeff
  let F := E - c • D
  have fn : F ≠ 0 := fun e => en (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp e).symm⟩)
  have fi := L.inj F (L.space.sub_mem he (L.space.smul_mem _ hd)) fn
  have sub : (rowMap F V).range ≤ U.ker := by
    rintro _ ⟨x,rfl⟩
    change U (V.mulVecLin (E x - c • D x)) = 0
    rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero]
    exact (DFunLike.congr_fun hc x).symm
  have low := kernel_bound V F fi
  have upper := Submodule.finrank_mono sub
  have ur := U.finrank_range_add_finrank_ker
  have vr := V.mulVecLin.finrank_range_add_finrank_ker
  have fr := (rowMap F V).finrank_range_add_finrank_ker
  have ku : finrank K U.ker = 1 := by
    rw [rank,show finrank K (P K) = 3 by simp [P]] at ur
    omega
  have kv : finrank K V.mulVecLin.ker = 1 := by
    have eq : V.mulVecLin.range = ⊤ := LinearMap.range_eq_top.mpr sur
    rw [eq,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at vr
    omega
  have bad := Nat.add_le_add (upper.trans ku.le) (low.trans kv.le)
  rw [fr,show finrank K (P K) = 3 by simp [P]] at bad
  omega

theorem v_rank (hr : Fintype.card I = 26) (h : Dense (Chosen a L 3)) (i : I) :
    (a.V i).rank ≤ 2 := by
  have ne := no_surj a L hr h i
  change finrank K (a.V i).mulVecLin.range ≤ 2
  by_contra! big
  apply ne
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (a.V i).mulVecLin.range.finrank_le (by simp;omega)

end
end Rank334

#print axioms Rank334.v_rank
