module

public import TightBound40

@[expose] public section

/-! For a chart of maximal restriction rank, every infinitesimal change
in the chart sends a kernel element into the old restricted image. This
uses finite exceptional sets of scalars only. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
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

variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {S : Set (V K)} {n : ℕ}

def chartMap (a : Square K I) (η : V K) :
    Chart K →ₗ[K] Full.space a η →ₗ[K] Rank38.PhysMap K where
  toFun J := (restrictMap J).domRestrict (Full.space a η)
  map_add' := by
    intro J B
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro T
    change x.val (T*(J+B)) = x.val (T*J) + x.val (T*B)
    rw [Matrix.mul_add,map_add]
  map_smul' := by
    intro c J
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro T
    change x.val (T*(c • J)) = c • x.val (T*J)
    rw [Matrix.mul_smul,map_smul]

theorem chart_range (a : Square K I) (η : V K) (J : Chart K) :
    (chartMap a η J).range = restricted a η J := LinearMap.range_domRestrict _ _

def MaxChart (a : Square K I) (η : V K) (J : Chart K) : Prop :=
  ∀ B : Chart K, finrank K (chartMap a η J).ker ≤ finrank K (chartMap a η B).ker

theorem MaxChart.moves [Infinite K] (mx : MaxChart a η J) (Q : Full.PhysMap K)
    (mem : Q ∈ Full.space a η) (zero : restrictMap J Q = 0) (B : Chart K) :
    restrictMap B Q ∈ restricted a η J := by
  rw [← chart_range]
  refine tangent (X:=↥(Full.space a η)) (Y:=Rank38.PhysMap K) (chartMap a η J) (chartMap a η B) ?_ ⟨Q,mem⟩ zero
  intro t
  rw [← map_smul,← map_sub (chartMap a η) B (t • J)]
  have hi := mx (B-t • J)
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(Full.space a η)) (V₂:=Rank38.PhysMap K) (chartMap a η J)
  have d' := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(Full.space a η)) (V₂:=Rank38.PhysMap K) (chartMap a η (B-t • J))
  omega

def varyChart (J : Chart K) (r : V K) : V K →ₗ[K] Chart K where
  toFun x := (r ⬝ᵥ x) • J - vecMulVec (J *ᵥ x) r
  map_add' := by
    intro x y
    rw [dotProduct_add,add_smul,mulVec_add,add_vecMulVec]
    abel
  map_smul' := by
    intro c x
    rw [dotProduct_smul,mulVec_smul,smul_vecMulVec,smul_eq_mul,mul_smul,smul_sub,RingHom.id_apply]

theorem varies_zero (J : Chart K) (r x : V K) : varyChart J r x *ᵥ x = 0 := by
  change ((r ⬝ᵥ x) • J - vecMulVec (J *ᵥ x) r) *ᵥ x = 0
  rw [sub_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,sub_self]

theorem chart_comparison (a : Square K I) (η : V K) (B : Chart K)
    (hf : B *ᵥ f = 0) (ker : J.mulVecLin.ker = Submodule.span K {f}) (hR : J*R = 1) :
    (chartMap a η J).ker ≤ (chartMap a η B).ker := by
  have eq : B = B*R*J := by
    have em (x : V K) : x - R *ᵥ (J *ᵥ x) ∈ Submodule.span K {f} := by
      rw [← ker,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,mulVec_mulVec,hR,one_mulVec,sub_self]
    have all (x : V K) : B *ᵥ x = (B*R*J) *ᵥ x := by
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (em x)
      have h := congrArg (fun y => B *ᵥ y) hc
      rw [mulVec_smul,hf,smul_zero,mulVec_sub,mulVec_mulVec,mulVec_mulVec] at h
      exact sub_eq_zero.mp h.symm
    ext i j
    simpa using congrFun (all (Pi.single j 1)) i
  intro Q hQ
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro T
  change Q.val (T*B) = 0
  conv_lhs => rw [eq,← Matrix.mul_assoc]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hQ) (T*(B*R))

theorem maximal_charts (a : Square K I) (η : V K) :
    ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ f ∈ W, ∀ J : Chart K, ∀ R : Test K, J.mulVecLin.ker = Submodule.span K {f} →
        J*R = 1 → MaxChart a η J := by
  classical
  have ex : ∃ m : ℕ, ∃ J : Chart K, finrank K (chartMap a η J).ker = m := ⟨_,0,rfl⟩
  let m := Nat.find ex
  obtain ⟨B,hB⟩ := Nat.find_spec ex
  have hk : B.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,xn⟩ := B.mulVecLin.ker.ne_bot_iff.mp hk
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ xn
  let T := (chartMap a η).comp (varyChart B r)
  have atx : varyChart B r x = B := by
    change (r ⬝ᵥ x) • B - vecMulVec (B *ᵥ x) r = B
    rw [hr,show B *ᵥ x = 0 from hx,one_smul,zero_vecMulVec,sub_zero]
  refine ⟨_,kernel_open (X:=↥(Full.space a η)) (Y:=Rank38.PhysMap K) T m,⟨x,?_⟩,?_⟩
  · change finrank K (chartMap a η (varyChart B r x)).ker ≤ m
    rw [atx]
    exact hB.le
  intro g hg J R ker hR C
  exact (Submodule.finrank_mono (chart_comparison a η _ (varies_zero B r g) ker hR)).trans
    (le_trans hg (Nat.find_min' ex ⟨C,rfl⟩))

end
end Length39.Small

#print axioms Length39.Small.MaxChart.moves
#print axioms Length39.Small.maximal_charts



