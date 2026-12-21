module

public import Almost40

@[expose] public section

/-! A three-space with minimum evaluation rank two admits no compression of a kernel plane, so some map has rank at least three. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

theorem tangent [Infinite K] (A B : X →ₗ[K] Y)
    (maximal : ∀ t : K, finrank K (B - t • A).range ≤ finrank K A.range)
    (x : X) (hx : A x = 0) : B x ∈ A.range := by
  by_contra out
  let L := Submodule.span K {B x}
  let P := L.mkQ.comp A
  let Q := L.mkQ.comp B
  have sub : P.ker ≤ A.ker := by
    intro y hy
    have h : A y ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hy
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    by_cases cn : c = 0
    · rw [LinearMap.mem_ker,← hc,cn,zero_smul]
    exact (out ((Submodule.smul_mem_iff _ cn).mp (by rw [hc]; exact ⟨_,rfl⟩))).elim
  obtain ⟨t,ht⟩ := (finite_drop P Q).exists_notMem
  have hi : finrank K P.range ≤ finrank K (Q - t • P).range := le_of_not_gt ht
  let T := B - t • A
  have eq : Q - t • P = L.mkQ.comp T := by
    unfold Q P T
    rw [LinearMap.comp_sub,LinearMap.comp_smul]
  rw [eq] at hi
  have strict : T.ker < (L.mkQ.comp T).ker := by
    apply lt_of_le_not_ge
    · intro y hy
      rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hy,map_zero]
    intro back
    have e : T x = B x := by
      rw [show T = B-t • A from rfl,LinearMap.sub_apply,LinearMap.smul_apply,hx,smul_zero,sub_zero]
    have h : x ∈ (L.mkQ.comp T).ker := by
      rw [LinearMap.mem_ker,LinearMap.comp_apply,e]
      exact (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton _))
    exact out (by rw [← e,LinearMap.mem_ker.mp (back h)];exact A.range.zero_mem)
  have low := Submodule.finrank_lt_finrank_of_lt strict
  have le := Submodule.finrank_mono sub
  have d := A.finrank_range_add_finrank_ker
  have p := P.finrank_range_add_finrank_ker
  have q := (L.mkQ.comp T).finrank_range_add_finrank_ker
  have r := T.finrank_range_add_finrank_ker
  have upper : finrank K T.range ≤ finrank K A.range := maximal t
  omega

end

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

structure Physical (T : H →ₗ[K] End K (V K)) : Prop where
  dim : finrank K H = 3
  inj : Function.Injective T
  high : ∀ v, v ≠ 0 → 2 ≤ finrank K (T.flip v).range

namespace Physical
variable (P : Physical T)
include P

theorem low (v : V K) (vn : v ≠ 0) : finrank K (T.flip v).ker ≤ 1 :=
  (show ∀ a b c : ℕ, 2 ≤ a → a+b=c → c=3 → b ≤ 1 by omega) _ _ _
    (P.high _ vn) (T.flip v).finrank_range_add_finrank_ker P.dim

theorem kernel {i : H} (ni : i ≠ 0) {v : V K} (vn : v ≠ 0) (z : T i v = 0) :
    (T.flip v).ker = Submodule.span K {i} :=
  (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show i ∈ (T.flip v).ker from z))
    ((P.low _ vn).trans_eq (finrank_span_singleton ni).symm)).symm

theorem no_compression [IsAlgClosed K] (i : H) (ni : i ≠ 0) (low : finrank K (T i).range ≤ 2)
    (all : ∀ j, ∀ v ∈ (T i).ker, T j v ∈ (T i).range) : False := by
  let X := (T i).ker
  let Y := (T i).range
  have dx : 2 ≤ finrank K X := by
    have e := (T i).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at e
    unfold X
    omega
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos ((by decide : 0 < 2).trans_le dx)
  let F : H →ₗ[K] X →ₗ[K] Y :=
    { toFun h := ((T h).domRestrict X).codRestrict Y (fun v => all _ _ v.property)
      map_add' := by
        intro h k
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_add T h k) v.val)
      map_smul' := by
        intro c h
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_smul T c h) v.val) }
  obtain ⟨D,hD⟩ := Submodule.exists_isCompl (Submodule.span K {i})
  have dk := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {i}) D
  rw [hD.sup_eq_top,hD.inf_eq_bot,finrank_top,finrank_bot,finrank_span_singleton ni,P.dim] at dk
  obtain ⟨j,jn,x,xn,z⟩ := some_singular (K:=K) (X:=X) (Y:=Y) (H:=D)
    (F.domRestrict D) (by omega) (low.trans dx)
  have mem : j.val ∈ (T.flip x.val).ker := by
    change T j.val x.val = 0
    exact congrArg Subtype.val (show (F j.val) x = 0 from z)
  have nz : x.val ≠ 0 := fun e => xn (Subtype.ext e)
  have eq := P.kernel ni nz (show T i x.val = 0 from x.property)
  have zero : j.val ∈ (Submodule.span K {i} ⊓ D : Submodule K H) := ⟨eq.le mem,j.property⟩
  exact jn (Subtype.ext (hD.inf_eq_bot.le zero))

theorem wide [IsAlgClosed K] : ∃ i, 3 ≤ finrank K (T i).range := by
  by_contra! no
  have ex : ∃ n, ∃ i, finrank K (T i).ker = n := ⟨_,0,rfl⟩
  classical
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  have best (j : H) : finrank K (T j).range ≤ finrank K (T i).range := by
    have := hi.le.trans (Nat.find_min' ex ⟨j,rfl⟩)
    have := (T i).finrank_range_add_finrank_ker
    have := (T j).finrank_range_add_finrank_ker
    omega
  have ni : i ≠ 0 := by
    intro e
    let _ : Nontrivial H := Module.nontrivial_of_finrank_pos ((by decide : 0<3).trans_le P.dim.ge)
    obtain ⟨j,jn⟩ := exists_ne (0 : H)
    have d := best j
    rw [e,map_zero,LinearMap.range_zero,finrank_bot] at d
    exact jn (P.inj ((LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero d))).trans (map_zero _).symm))
  apply P.no_compression i ni (Nat.le_of_lt_succ (no _))
  intro j v hv
  apply tangent (T i) (T j) _ _ hv
  intro t
  rw [← map_smul,← map_sub]
  exact best _

end Physical

end
end Length39.Four.Relations
