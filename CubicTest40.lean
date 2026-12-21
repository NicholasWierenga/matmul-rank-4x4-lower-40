module

public import CubicAlternate40
public import CubicChain40

@[expose] public section

/-! Use the basis 1, X, X² and a monic cubic p.
The first three coefficients of the remainder modulo p
read the relations on the quotient by the p direction. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}

namespace Split
variable (A : Split a η S g q)
include A

open Five39

def proj (i : ℕ) := (dotProductEquiv K (Fin 4)).symm
  (((lcoeff K i) - A.p.coeff i • (lcoeff K 3)).comp A.cubics)

theorem proj_val (i : ℕ) (u : V K) :
    u ⬝ᵥ A.proj i = (A.cubics u).coeff i - A.p.coeff i * (A.cubics u).coeff 3 :=
  (dotProduct_comm _ _).trans
    (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply _) u)

theorem pw (i : ℕ) : A.w ⬝ᵥ A.proj i = 0 := by
  rw [proj_val,A.wval,show A.p.coeff 3 = 1 from A.dp ▸ A.norm.coeff_natDegree,mul_one,sub_self]

theorem pu (i k : ℕ) (hk : k < 3) : A.u k ⬝ᵥ A.proj i = if i=k then 1 else 0 := by
  rw [proj_val,A.uval (by omega : k<4),coeff_X_pow,coeff_X_pow,ite_eq_right (by omega : 3≠k),
    mul_zero,sub_zero]

theorem pn (i : ℕ) (hi : i < 3) : A.next ⬝ᵥ A.proj i = -(A.p.coeff i) := by
  rw [next,sub_dotProduct,pw,sub_zero,proj_val,A.uval (by decide : 3<4),coeff_X_pow,
    coeff_X_pow,ite_eq_right (by omega : i≠3),ite_eq_left rfl,mul_one,zero_sub]

theorem sep (x y : F η) (eq : A.act A.w A.t x = A.act A.w A.b y) : x = 0 ∧ y = 0 := by
  let B := B0 a η
  let D : B := ⟨_,line_mem (A.T A.t) ⟨x,rfl⟩⟩
  let E : B := ⟨_,line_mem (A.T A.b) ⟨y,rfl⟩⟩
  have e : D = E := times_injective A.base.win.prep (le_refl B) A.wn eq
  have h : vecMulVec (A.T A.t) x.val = vecMulVec (A.T A.b) y.val :=
    a.beta_injective (congrArg Subtype.val e)
  obtain ⟨v,vt,vb⟩ := unit_separate _ _ A.out
  have d := congrArg (fun P => v ᵥ* P) h
  change v ᵥ* vecMulVec (A.T A.t) x.val = v ᵥ* vecMulVec (A.T A.b) y.val at d
  rw [vecMul_vecMulVec,vecMul_vecMulVec,vt,vb,one_smul,zero_smul] at d
  rw [d,vecMulVec_zero] at h
  exact ⟨Subtype.ext d,Subtype.ext (((outerProduct_eq_zero_iff _ _).mp h.symm).resolve_left
    (fun e => A.bn (A.T.injective (e.trans A.T.map_zero.symm))))⟩

def read3 : Relations K I →ₗ[K] Triple (I → K) :=
  (pick (A.proj 0)).prod ((pick (A.proj 1)).prod (pick (A.proj 2)))

def pack3 : Triple (F η) →ₗ[K] Relations K I :=
  (A.slot (A.u 0) (A.u 1)).coprod
    ((A.slot (A.u 1) (A.u 2)).coprod (A.slot (A.u 2) A.next))

theorem pack_mem (w : Triple (F η)) : A.pack3 w ∈ active a η := by
  apply Submodule.add_mem
  · exact A.slot_in _ _ (by rw [uval _ (by decide : 0<4),uval _ (by decide : 1<4)];simp) w.1
  apply Submodule.add_mem
  · exact A.slot_in _ _ (by rw [uval _ (by decide : 1<4),uval _ (by decide : 2<4),pow_one,sq,sub_self];simp) w.2.1
  exact A.slot_in _ _ (by
    rw [next,map_sub,uval _ (by decide : 2<4),uval _ (by decide : 3<4),wval]
    exact ⟨1,by ring⟩) w.2.2

theorem slot_values (x y z : F η) (i : ℕ) (hi : i<3) :
    A.pack3 (x,y,z) (A.proj i) =
      ((if i = 0 then 1 else 0 : K) • A.act A.w A.t x -
        (if i = 1 then 1 else 0 : K) • A.act A.w A.b x) +
      (((if i = 1 then 1 else 0 : K) • A.act A.w A.t y -
        (if i = 2 then 1 else 0 : K) • A.act A.w A.b y) +
      ((if i = 2 then 1 else 0 : K) • A.act A.w A.t z -
        (-(A.p.coeff i)) • A.act A.w A.b z)) := by
  change A.slot (A.u 0) (A.u 1) x (A.proj i) +
    (A.slot (A.u 1) (A.u 2) y (A.proj i) + A.slot (A.u 2) A.next z (A.proj i)) = _
  rw [slot_val _ _ _ _ _ (A.pw i),slot_val _ _ _ _ _ (A.pw i),slot_val _ _ _ _ _ (A.pw i),
    A.pu i 0 (by decide),A.pu i 1 (by decide),A.pu i 2 (by decide),A.pn i hi]

def chain [IsAlgClosed K] : Chain K (Relations K I) (I → K) (F η) where
  dim := Nat.add_right_cancel (hyper_dim _ A.base.win.prep.hη)
  A := active a η
  cap := cap_active A.toModel5
  L := A.act A.w A.t
  R := A.act A.w A.b
  sep := A.sep
  c₀ := -(A.p.coeff 0)
  c₁ := -(A.p.coeff 1)
  c₂ := -(A.p.coeff 2)
  read := A.read3
  pack := A.pack3
  mem := A.pack_mem
  test := by
    intro x y z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change A.pack3 _ (A.proj 0) = _
      rw [slot_values _ _ _ _ 0 (by decide)]
      simp
    · change A.pack3 _ (A.proj 1) = _
      rw [slot_values _ _ _ _ 1 (by decide)]
      simp
      abel
    change A.pack3 _ (A.proj 2) = _
    rw [slot_values _ _ _ _ 2 (by decide)]
    simp
    abel


end Split

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Split.chain
