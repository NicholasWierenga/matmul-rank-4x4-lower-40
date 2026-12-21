module

public import CommonDirection40
public import PlanePairing40
public import LowInjection40

@[expose] public section

/-! On a suitable plane the chart restriction is injective, and
its image cannot contain both coordinate copies of any nonzero row. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {B : Submodule K (Chart K)} {u v : P3 K} {D : ColMap K}

abbrev Rows (K : Type*) := P3 K × P3 K

def pairEval (p : Rows K) : Chart K →ₗ[K] Pair K :=
  (Rank38.rowEval p.1).prod (Rank38.rowEval p.2)

def probe (B : Submodule K (Chart K)) (p : Rows K) :
    B × B × V K →ₗ[K] Pair K × Pair K where
  toFun xyz := ((p.1 ᵥ* xyz.1.val - xyz.2.2,p.2 ᵥ* xyz.1.val),
    (p.1 ᵥ* xyz.2.1.val,p.2 ᵥ* xyz.2.1.val - xyz.2.2))
  map_add' := by
    rintro ⟨X,Y,s⟩ ⟨Z,W,t⟩
    simp only [Submodule.coe_add,vecMul_add,Prod.mk_add_mk]
    rw [add_sub_add_comm,add_sub_add_comm]
  map_smul' := by
    rintro c ⟨X,Y,s⟩
    simp [vecMul_smul,smul_sub]

def Rigid (B : Submodule K (Chart K)) (p : Rows K) := Function.Injective (probe B p)

theorem rigid_open (B : Submodule K (Chart K)) : OpenLine K {p | Rigid B p} := by
  apply affine_inj (probe B)
  intro x y
  refine ⟨probe B y - probe B 0,?_⟩
  intro t
  apply LinearMap.ext
  rintro ⟨X,Y,s⟩
  simp [probe,add_vecMul,smul_vecMul,smul_sub]
  abel_nf
  trivial

theorem diagonal [CharZero K] (d : D ∈ SixLimit.sym B) (inj : Function.Injective D)
    {X : Chart K} (m : X ∈ B) (rk : 2 ≤ finrank K X.vecMulLinear.range) :
    ∃ v, (v ᵥ* X) ⬝ᵥ D v ≠ 0 := by
  by_contra! no
  have le : X.vecMulLinear.range ≤ coordinateOrthogonal D.range := by
    rintro _ ⟨v,rfl⟩ _ ⟨y,rfl⟩
    change D y ⬝ᵥ (v ᵥ* X) = 0
    have e := no (v+y)
    rw [add_vecMul,map_add,add_dotProduct,dotProduct_add,dotProduct_add,no,no,d _ m y v,
      zero_add,add_zero,← two_mul] at e
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  have h := rk.trans (Submodule.finrank_mono le)
  rw [finrank_coordinateOrthogonal,Fintype.card_fin,LinearMap.finrank_range_of_inj inj,
    show finrank K (P3 K) = 3 by simp [P3]] at h
  contradiction

theorem rigid_exists [CharZero K] [IsAlgClosed K] (G : Low a η J R f) (rect : RectBound K 3 33) :
    {p | Rigid (projected a η J) p}.Nonempty := by
  obtain ⟨u,_,h⟩ := firm_on G rect Set.univ (by intro x hx y;simp) Set.univ_nonempty
  obtain ⟨D,d,inj⟩ := G.has_injection rect
  let B := projected a η J
  obtain ⟨⟨X,m⟩,hx,nx⟩ := ((Rank38.rowEval u).domRestrict B).ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp h.dim.ge)
  have ux : u ᵥ* X = 0 := hx
  have xn : X ≠ 0 := fun e => nx (Subtype.ext e)
  obtain ⟨v,nz⟩ := diagonal d inj m (h.rk _ m ux xn)
  refine ⟨(u,v),(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨⟨Y,my⟩,⟨Z,mz⟩,s⟩ zero
  change ((u ᵥ* Y - s,v ᵥ* Y),(u ᵥ* Z,v ᵥ* Z - s)) = ((0,0),(0,0)) at zero
  simp only [Prod.mk.injEq,sub_eq_zero] at zero
  obtain ⟨⟨uy,vy⟩,uz,vz⟩ := zero
  have kill (W : Chart K) (mw : W ∈ B) (uw : u ᵥ* W = 0) (z : (v ᵥ* W) ⬝ᵥ D v = 0) : W = 0 := by
    obtain ⟨b,rfl⟩ := h.mult m ux xn mw uw
    rw [vecMul_smul,smul_dotProduct,smul_eq_mul] at z
    rw [(mul_eq_zero.mp z).resolve_right nz,zero_smul]
  have zz := kill Z mz uz (by rw [vz,← uy,d _ my,vy,zero_dotProduct])
  rw [zz,vecMul_zero] at vz
  have yz := kill Y my (uy.trans vz.symm) (by rw [vy,zero_dotProduct])
  exact Prod.ext (Subtype.ext yz) (Prod.ext (Subtype.ext zz) vz.symm)

variable {p : Rows K}
theorem Rigid.no_rows (h : Rigid B p) {s : V K}
    (hx : (s,0) ∈ B.map (pairEval p)) (hy : (0,s) ∈ B.map (pairEval p)) : s = 0 := by
  obtain ⟨X,m,e⟩ := hx
  obtain ⟨Y,n,k⟩ := hy
  change (p.1 ᵥ* X,p.2 ᵥ* X) = _ at e
  change (p.1 ᵥ* Y,p.2 ᵥ* Y) = _ at k
  rw [Prod.mk.injEq] at e k
  have z : probe B p (⟨X,m⟩,⟨Y,n⟩,s) = 0 := by
    change ((p.1 ᵥ* X-s,p.2 ᵥ* X),(p.1 ᵥ* Y,p.2 ᵥ* Y-s)) = ((0,0),(0,0))
    rw [e.1,e.2,k.1,k.2,sub_self]
  exact congrArg (fun b => b.2.2) (h (z.trans (map_zero _).symm))

theorem Rigid.inj (h : Rigid B p) : Function.Injective ((pairEval p).domRestrict B) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨X,m⟩ e
  change (p.1 ᵥ* X,p.2 ᵥ* X) = (0,0) at e
  have z : probe B p (⟨X,m⟩,0,0) = 0 := by
    change ((p.1 ᵥ* X-0,p.2 ᵥ* X),(p.1 ᵥ* (0 : Chart K),p.2 ᵥ* (0 : Chart K)-0)) = ((0,0),(0,0))
    rw [sub_zero,e,vecMul_zero,vecMul_zero,sub_zero]
  exact congrArg Prod.fst (h (z.trans (map_zero _).symm))

theorem Rigid.size (h : Rigid B p) : finrank K (B.map (pairEval p)) = finrank K B := by
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj h.inj]

end Glue
end
end Length39.Small


namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {B : Submodule K (Chart K)} {p : Rows K}

theorem Rigid.duals (h : Rigid B p) (dim : finrank K B = 5) :
    (∃ x : P3 K, p.1 ⬝ᵥ x = 1 ∧ p.2 ⬝ᵥ x = 0) ∧
    (∃ y : P3 K, p.1 ⬝ᵥ y = 0 ∧ p.2 ⬝ᵥ y = 1) := by
  have exists_k (u : P3 K) : ∃ X ∈ B, X ≠ 0 ∧ u ᵥ* X = 0 := by
    let E := (Rank38.rowEval u).domRestrict B
    obtain ⟨⟨X,m⟩,k,n⟩ := E.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
      (by change finrank K (V K) < finrank K B;rw [dim];simp [V]))
    exact ⟨X,m,fun equal => n (Subtype.ext equal),k⟩
  have sep (X : Chart K) (m : X ∈ B) (n : X ≠ 0)
      (a : p.1 ᵥ* X = 0) (b : p.2 ᵥ* X = 0) : False := by
    have zero : (pairEval p).domRestrict B (⟨X,m⟩ : B) = 0 := Prod.ext a b
    exact n (congrArg Subtype.val (h.inj (zero.trans (map_zero _).symm)))
  constructor
  · have out : p.1 ∉ Submodule.span K {p.2} := by
      intro sub
      obtain ⟨X,m,n,k⟩ := exists_k p.2
      obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp sub
      exact sep X m n (by rw [← e,smul_vecMul,k,smul_zero]) k
    obtain ⟨x,a,b⟩ := separate3 out
    exact ⟨x,(dotProduct_comm _ _).trans b,(dotProduct_comm _ _).trans a⟩
  have out : p.2 ∉ Submodule.span K {p.1} := by
    intro sub
    obtain ⟨X,m,n,k⟩ := exists_k p.1
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp sub
    exact sep X m n k (by rw [← e,smul_vecMul,k,smul_zero])
  obtain ⟨x,a,b⟩ := separate3 out
  exact ⟨x,(dotProduct_comm _ _).trans a,(dotProduct_comm _ _).trans b⟩

theorem Rigid.ker (h : Rigid B p) (dim : finrank K B = 5)
    {μ : P3 K} (n : μ ≠ 0) (a : p.1 ⬝ᵥ μ = 0) (b : p.2 ⬝ᵥ μ = 0) :
    (pairEval p).ker = fibres μ := by
  obtain ⟨⟨x,px,qx⟩,⟨y,py,qy⟩⟩ := h.duals dim
  have onto : Function.Surjective (pairEval p) := by
    rintro ⟨s,t⟩
    refine ⟨vecMulVec x s + vecMulVec y t,?_⟩
    change (p.1 ᵥ* _,p.2 ᵥ* _) = _
    simp only [vecMul_add,vecMul_vecMulVec,px,py,qx,qy,one_smul,zero_smul,add_zero,zero_add]
  have size := (pairEval p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (Pair K) = 8 by
        simp [Pair,Module.finrank_prod,V],
      show finrank K (Chart K) = 12 by simp [Chart,Module.finrank_matrix]] at size
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨s,rfl⟩
    change (p.1 ᵥ* vecMulVec μ s,p.2 ᵥ* vecMulVec μ s) = (0,0)
    rw [vecMul_vecMulVec,vecMul_vecMulVec,a,b,zero_smul]
  rw [dim_fibres n]
  exact (Nat.add_left_cancel (show 8 + finrank K (pairEval p).ker = 8 + 4 from size)).le

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.Rigid.ker
