module

public import RepresentationSix39

@[expose] public section

/-! A row test separates a pure table from the removed point. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}

namespace Representation
variable {C : Common a η} (L : Representation C D)
variable {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)


include inside prep in
theorem detect_mod (x y : Common.Domain a η) (hx : P.π (C.merge x) = 0)
    (hy : P.π (C.merge y) ≠ 0) :
    ∃ u, L.T x u = 0 ∧ L.T y u ≠ 0 := by
  let A := (LinearMap.mulRight K (C.merge x)).comp (words a η)
  have into (u : V K) : A u ∈ P.π.ker := by
    change P.π (words a η u * C.merge x) = 0
    rw [P.comm _ (words_mem _ _ _),hx,mul_zero]
  let B := (A.codRestrict P.π.ker into).prod
    ((dotProductBilin K K x.2).prod (dotProductBilin K K y.2))
  have ne : B.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod,Module.finrank_prod,finrank_self,show finrank K (V K) = 4 by simp [V]]
    have lo := P.small
    omega)
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp ne
  have eq := LinearMap.mem_ker.mp hu
  have x0 : words a η u * C.merge x = 0 := congrArg Subtype.val (congrArg Prod.fst eq)
  have xu : x.2 ⬝ᵥ u = 0 := congrArg (fun t => t.2.1) eq
  have yu : y.2 ⬝ᵥ u = 0 := congrArg (fun t => t.2.2) eq
  refine ⟨u,?_,?_⟩
  · rw [L.law,xu,zero_smul,add_zero] at x0
    exact a.beta_injective (x0.trans (map_zero _).symm)
  intro e
  have mn : words a η u ≠ 0 := fun h => un (words_injective a η prep.hη
    (h.trans (map_zero _).symm))
  have z : words a η u * P.π (C.merge y) = 0 := by
    rw [← P.comm _ (words_mem _ _ _),L.value e,yu,zero_smul,map_zero]
  exact hy ((P.good _ (words_mem _ _ _) _ ⟨_,inside ⟨y,rfl⟩,rfl⟩ z).resolve_left mn)

theorem pure_zero {x : Common.Domain a η} (h : V K) (d : D)
    (eq : L.T x = simpleTable D h d) (b : V K) (hb : h ⬝ᵥ b = 0) (u : V K) :
    L.T x u *ᵥ b = 0 := by
  have e := congrArg (evaluate b) eq
  rw [evaluate_simple,hb,zero_smul] at e
  exact DFunLike.congr_fun e u

theorem pure_live {x : Common.Domain a η} (h : V K) (d : D)
    (eq : L.T x = simpleTable D h d) (b u : V K) (live : L.T x u ≠ 0)
    (z : L.T x u *ᵥ b = 0) : h ⬝ᵥ b = 0 := by
  rw [eq] at live z
  change vecMulVec (d.val u) h *ᵥ b = 0 at z
  rw [vecMulVec_mulVec,op_smul_eq_smul] at z
  exact (smul_eq_zero.mp z).resolve_right
    (fun e => live (by change vecMulVec (d.val u) h = 0; rw [e,zero_vecMulVec]))

include inside prep in
theorem unique_mod {x y : Common.Domain a η} {h g b : V K} {d e : D}
    (eq : L.T x = simpleTable D h d) (eg : L.T y = simpleTable D g e)
    (hy : P.π (C.merge y) ≠ 0)
    (rel : ∃ c : K, c • P.π (C.merge x) = P.π (C.merge y))
    (hb : h ⬝ᵥ b = 0) : g ⬝ᵥ b = 0 := by
  obtain ⟨c,hc⟩ := rel
  have z : P.π (C.merge (y-c • x)) = 0 := by
    rw [map_sub,map_smul,map_sub,map_smul,hc,sub_self]
  obtain ⟨u,hu,live⟩ := L.detect_mod P inside prep _ y z hy
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at hu
  apply L.pure_live g e eg b u live
  rw [sub_eq_zero.mp hu,smul_mulVec,L.pure_zero h d eq b hb u,smul_zero]

theorem unique_dead {x y : Common.Domain a η} {h g b : V K} {d e : D}
    (eq : L.T x = simpleTable D h d) (eg : L.T y = simpleTable D g e)
    (hx : P.π (C.merge x) = 0) (hy : P.π (C.merge y) = 0)
    (xn : L.T x ≠ 0) (yn : L.T y ≠ 0)
    (hb : h ⬝ᵥ b = 0) : g ⬝ᵥ b = 0 := by
  let U := (P.π.comp C.merge).ker
  have ne : x ≠ 0 := fun t => xn (by rw [t,map_zero])
  have line : Submodule.span K {x} = U := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((P.lost C.merge C.merge_inj).trans_eq (finrank_span_singleton ne).symm)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (line.ge (show y ∈ U from hy))
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp yn
  apply L.pure_live g e eg b u hu
  rw [map_smul,LinearMap.smul_apply,smul_mulVec,L.pure_zero h d eq b hb u,smul_zero]

end Representation
end
end Length39.Section
