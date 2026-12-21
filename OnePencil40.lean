module

public import VanishFull40
public import NoDual26
public import NoDual27
public import HankelRows
public import NoSharedImage
public import Seventeen40
public import StarNozero40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

/-- An injective pencil over the plane that annihilates the rank-one member. -/
structure Pencil (a : Square K I) (η : V K) (S : Set (V K)) where
  A : Narrow a η S
  p : V K
  s : V K
  t : V K
  pn : p ≠ 0
  sn : s ≠ 0
  ht : p ⬝ᵥ t = 1
  mem : tensor p s ∈ fullMaps a η
  J : Chart K
  R : Test K
  right : J * R = 1
  line : J.mulVecLin.ker = Submodule.span K {p}
  image : J.vecMulLinear.range = coordinateHyperplane p
  D : Maps K
  E : Maps K
  left : D ∈ fullMaps a η
  other : E ∈ fullMaps a η
  regular : two_regular (D.comp J.vecMulLinear) (E.comp J.vecMulLinear)

theorem make (A : Narrow a η S) (bad : ¬ NoLine a η) : Nonempty (Pencil a η S) := by
  unfold NoLine at bad
  push Not at bad
  obtain ⟨F,fn,low⟩ := bad
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp (show F.val ≠ 0 from fun h => fn (Subtype.ext h))
  let s := F.val x
  have sn : s ≠ 0 := hx
  have same := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show s ∈ F.val.range from ⟨x,rfl⟩))
    ((Nat.le_of_lt_succ low).trans_eq (finrank_span_singleton sn).symm)
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ sn
  let ℓ := (dotProductBilin K K y).comp F.val
  obtain ⟨p,hp⟩ := (dotProductEquiv K (Fin 4)).surjective ℓ
  have eq (v : V K) : F.val v = (p ⬝ᵥ v) • s := by
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (same.ge (show F.val v ∈ F.val.range from ⟨v,rfl⟩))
    rw [show p ⬝ᵥ v = y ⬝ᵥ F.val v from DFunLike.congr_fun hp v,← hk,dotProduct_smul,hy,
      smul_eq_mul,mul_one]
  have norm : p ⬝ᵥ x = 1 := (show p ⬝ᵥ x = y ⬝ᵥ s from DFunLike.congr_fun hp x).trans hy
  have pn : p ≠ 0 := by intro h;rw [h,zero_dotProduct] at norm;exact zero_ne_one norm
  obtain ⟨J,R,right,line,image⟩ := chart_of_line p pn
  let _ : AddCommGroup (fullMaps a η) := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨Y,comp⟩ := Submodule.exists_isCompl (Submodule.span K {F})
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {F}) Y
  rw [comp.sup_eq_top,comp.inf_eq_bot,finrank_top,finrank_bot,finrank_span_singleton fn,A.three] at dim
  have : Nontrivial Y := Module.nontrivial_of_finrank_pos (show 0 < finrank K Y by omega)
  obtain ⟨D,dn⟩ := exists_ne (0 : Y)
  obtain ⟨E,free⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < finrank K Y by omega) dn
  have fm : tensor p s ∈ fullMaps a η := (show F.val = tensor p s from LinearMap.ext eq) ▸ F.property
  refine ⟨⟨A,p,s,x,pn,sn,norm,fm,J,R,right,line,image,D.val.val,E.val.val,D.val.property,
    E.val.property,?_⟩⟩
  intro c d cd
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra n
  have un : J.vecMulLinear u ≠ 0 :=
    fun h => n (rows_inj J R right (h.trans J.vecMulLinear.map_zero.symm))
  have z : ops a η F (J.vecMulLinear u) = 0 := by
    change F.val _ = 0
    rw [eq,show p ⬝ᵥ J.vecMulLinear u = 0 from image.le ⟨u,rfl⟩,zero_smul]
  have ker := A.physical.kernel fn un z
  let Q := c • D + d • E
  have q : Q.val ∈ Submodule.span K {F} := ker.le hu
  have zero : Q = 0 :=
    Subtype.ext (Submodule.disjoint_def.mp comp.disjoint _ q Q.property)
  exact cd.elim (fun h => h (free.eq_zero_of_pair zero).1) (fun h => h (free.eq_zero_of_pair zero).2)

namespace Pencil
variable (P : Pencil a η S)
include P

theorem narrow_dual [IsAlgClosed K] : finrank K (dualTest a η).range ≤ 25 := by
  have size := dual27 (a:=a) P.A.data.win.prep.hη P.A.data.size
  have three := (three_equal a η).trans P.A.three
  have four := P.A.full
  have pos : 0 < finrank K (planeValues a η) := by rw [three]; decide
  have many : finrank K (planeValues a η) < finrank K (fullZ a η) := by rw [three,four]; decide
  have n₁ := no_dual_27 P.A.data P.A.rect pos many.le
  have n₂ := no_dual_26 P.A.data P.A.rect pos many
  exact Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ (lt_of_le_of_ne size n₁)) n₂)

theorem avoid [IsAlgClosed K] :
    ∃ B ∈ fullMaps a η, Function.Injective (B.comp P.J.vecMulLinear) ∧
      P.s ∉ (B.comp P.J.vecMulLinear).range := by
  let D := P.D.comp P.J.vecMulLinear
  let E := P.E.comp P.J.vecMulLinear
  have inj : Function.Injective E := by
    simpa [E] using P.regular 0 1 (Or.inr one_ne_zero)
  have pair (t : K) : Function.Injective (D - t • E) := by
    simpa [D,E,sub_eq_add_neg] using P.regular 1 (-t) (Or.inl one_ne_zero)
  by_contra! all
  apply P.sn
  apply High39.Planes.no_common D E inj pair P.s (all P.E P.other inj)
  intro t
  have eq : (P.D - t • P.E).comp P.J.vecMulLinear = D - t • E := by
    rw [LinearMap.sub_comp,LinearMap.smul_comp]
  rw [← eq]
  exact all _ ((fullMaps a η).sub_mem P.left ((fullMaps a η).smul_mem _ P.other))
    (by rw [eq]; exact pair t)

theorem decompose (x : V K) : ∃ u, x = P.J.vecMulLinear u + (P.p ⬝ᵥ x) • P.t := by
  obtain ⟨u,hu⟩ := P.image.ge (show x - (P.p ⬝ᵥ x) • P.t ∈ coordinateHyperplane P.p from by
    change P.p ⬝ᵥ (x - (P.p ⬝ᵥ x) • P.t) = 0
    rw [dotProduct_sub,dotProduct_smul,P.ht,smul_eq_mul,mul_one,sub_self])
  exact ⟨u,sub_eq_iff_eq_add.mp hu.symm⟩

theorem first_zero [IsAlgClosed K] : finrank K (Rank344.D a η) = 0 := by
  obtain ⟨B,hB,inj,out⟩ := P.avoid
  let L := (B.comp P.J.vecMulLinear).range
  have ex : ∃ G ∈ fullMaps a η, G.comp P.J.vecMulLinear = B.comp P.J.vecMulLinear ∧ G P.t ∉ L := by
    by_cases h : B P.t ∈ L
    · refine ⟨B + tensor P.p P.s,(fullMaps a η).add_mem hB P.mem,?_,?_⟩
      · apply LinearMap.ext
        intro u
        change B (P.J.vecMulLinear u) + (P.p ⬝ᵥ P.J.vecMulLinear u) • P.s = B _
        rw [show P.p ⬝ᵥ P.J.vecMulLinear u = 0 from P.image.le ⟨u,rfl⟩,zero_smul,add_zero]
      intro e
      change B P.t + (P.p ⬝ᵥ P.t) • P.s ∈ L at e
      rw [P.ht,one_smul] at e
      exact out ((L.add_mem_iff_right h).mp e)
    exact ⟨B,hB,rfl,h⟩
  obtain ⟨G,hG,eq,miss⟩ := ex
  apply P.A.vanish G hG
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨u,hu⟩ := P.decompose x
  rw [hu,map_add,map_smul] at hx
  have z : P.p ⬝ᵥ x = 0 := by
    by_contra ne
    apply miss
    apply (Submodule.smul_mem_iff _ ne).mp
    rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)]
    exact L.neg_mem ⟨u,(DFunLike.congr_fun eq u).symm⟩
  rw [z,zero_smul,add_zero] at hu hx
  rw [hu]
  have e := (DFunLike.congr_fun eq u).symm.trans hx
  rw [inj (e.trans (map_zero _).symm),map_zero]

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.first_zero
