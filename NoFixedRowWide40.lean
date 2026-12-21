module

public import FixedLineWide40

@[expose] public section

/-! Every first word gives a four-parameter family of
symmetrizers of the full response restricted to its chart. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


structure Panel (a : Square K I) (η : V K) (S : Set (V K)) (f : V K)
    (c : I → Kˣ) (J : Chart K) (R : Test K) : Prop where
  box : Box a η S
  hf : f ∈ S
  pf : PairFree a η f
  rd : Ready (a.rescale c) η J R f

end
end Length39.WideFour

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}


abbrev viewAt (a : Square K I) (η : V K) (J : Chart K) :=
  (response a η).comp J.vecMulLinear

def symmSpace (a : Square K I) (η : V K) (J : Chart K) :
    Submodule K (P3 K →ₗ[K] V K) where
  carrier := {M | ∀ u v, viewAt a η J u (M v) = viewAt a η J v (M u)}
  zero_mem' := by intro u v;rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,map_zero]
  add_mem' := by
    intro A B hA hB u v
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,hA u v,hB u v]
  smul_mem' := by
    intro k A hA u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,hA u v]

def slice (a : Square K I) (η : V K) (J : Chart K) :
    D3 a η J →ₗ[K] V K →ₗ[K] P3 K →ₗ[K] V K where
  toFun d := (rowLinearEquiv.toLinearMap.comp (first a η J d)).flip
  map_add' := by
    intro d h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro u
    have add : first a η J (d+h) u = first a η J d u + first a η J h u := by
      apply a.gamma_injective
      rw [map_add,gamma_first,gamma_first,gamma_first]
      exact mul_add _ _ _
    simp only [LinearMap.flip_apply,LinearMap.add_apply,LinearMap.comp_apply,add,map_add]
  map_smul' := by
    intro k d
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro u
    have eq : first a η J (k • d) u = k • first a η J d u := by
      apply a.gamma_injective
      rw [map_smul,gamma_first,gamma_first]
      exact mul_smul_comm _ _ _
    simp only [LinearMap.flip_apply,LinearMap.smul_apply,LinearMap.comp_apply,eq,map_smul,RingHom.id_apply]

theorem slice_eq (a : Square K I) (η : V K) (J : Chart K)
    (d : D3 a η J) (x : V K) (u : P3 K) :
    slice a η J d x u = x ᵥ* first a η J d u := by
  change rowLinearEquiv (first a η J d u) x = _
  rw [rowLinearEquiv_apply,vecMulLinear_apply]

theorem symm (d : D3 (a.rescale c) η J) (x : V K) :
    slice (a.rescale c) η J d x ∈ symmSpace a η J := by
  intro u v
  rw [slice_eq,slice_eq]
  apply LinearMap.ext
  intro z
  change (x ᵥ* first (a.rescale c) η J d v) ᵥ* realize a η z (u ᵥ* J) =
    (x ᵥ* first (a.rescale c) η J d u) ᵥ* realize a η z (v ᵥ* J)
  rw [← compare_realize a η c J z u,← compare_realize a η c J z v,
    vecMul_vecMul,vecMul_vecMul,WideFour.exchange]

variable (P : Panel a η S f c J R)
include P
theorem first_big : 2 ≤ finrank K (D3 (a.rescale c) η J) := by
  have h := (Projection44.budget _ _ _ P.rd.core.hη (rows_inj _ _ P.rd.core.hR)
    P.rd.core.h1 P.rd.core.hnz).1
  rw [P.box.data.size,projected_dimension _ _ _ _ _ _ P.rd (P.box.data.win.center _ P.hf).1,
    P.box.data.win.dim _ P.hf] at h
  omega

theorem rows : Function.Injective J.vecMulLinear := rows_inj _ _ P.rd.core.hR

theorem image : J.vecMulLinear.range = coordinateHyperplane f :=
  chart_image _ (P.box.data.win.center _ P.hf).1 _ _ P.rd.core.hR P.rd.hf

theorem cap (un : u ≠ 0) : finrank K (viewAt a η J u).ker ≤ 2 := by
  have n : J.vecMulLinear u ≠ 0 := fun e => un (P.rows (e.trans J.vecMulLinear.map_zero.symm))
  have lo := response_two P.box.data.win.prep P.box.full.ge _ n
  have d := (response a η (J.vecMulLinear u)).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  exact (show ∀ r s : ℕ, 2 ≤ r → r+s=4 → s ≤ 2 by omega) _ _ lo d

theorem no_flat [IsAlgClosed K] (U : Submodule K (P3 K)) (du : finrank K U = 2)
    (L : Submodule K (V K)) (dl : finrank K L = 2)
    (zero : ∀ u ∈ U, ∀ x ∈ L, viewAt a η J u x = 0) : False := by
  apply P.box.no_flat P.hf P.pf (H:=U.map J.vecMulLinear)
    ((Submodule.equivMapOfInjective _ P.rows U).finrank_eq.symm.trans du)
    (by rintro _ ⟨u,_,rfl⟩; exact P.image.le ⟨u,rfl⟩) dl
  rintro _ ⟨u,hu,rfl⟩
  exact zero u hu

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.no_flat

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}



variable (P : Panel a η S f c J R) [IsAlgClosed K]
include P
theorem symm_rigid (L : Submodule K (V K)) (dL : finrank K L = 1)
    (kill : ∀ u, L ≤ (viewAt a η J u).ker) {T : P3 K →ₗ[K] V K}
    (hT : T ∈ symmSpace a η J)
    (zero : (L.mkQ.comp T) u = 0) : u = 0 ∨ L.mkQ.comp T = 0 := by
  by_cases h : u = 0
  · exact .inl h
  right
  by_contra nz
  let N := T.range ⊔ L
  have sub (v : P3 K) (z : (L.mkQ.comp T) v = 0) : N ≤ (viewAt a η J v).ker := by
    refine sup_le ?_ (kill v)
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.mem_ker,hT v w]
    exact kill w ((Submodule.Quotient.mk_eq_zero L).mp z)
  have dn := (Submodule.finrank_mono (sub u zero)).trans (P.cap h)
  have cnt := count_kernel L.mkQ N
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show L ≤ N from le_sup_right),dL] at cnt
  have sub' : (L.mkQ.comp T).range ≤ N.map L.mkQ := by
    rw [LinearMap.range_comp]
    exact Submodule.map_mono le_sup_left
  have lo := Submodule.finrank_mono sub'
  have nz' : finrank K (L.mkQ.comp T).range ≠ 0 := by
    intro e
    exact nz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e))
  have dc := (L.mkQ.comp T).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at dc
  exact P.no_flat (L.mkQ.comp T).ker (by omega) N (by omega)
    (fun v hv _ hx => sub v hv hx)

theorem mod_line (L : Submodule K (V K)) (dL : finrank K L = 1)
    (kill : ∀ u, L ≤ (viewAt a η J u).ker) :
    finrank K ((symmSpace a η J).map (L.mkQ.compRight K)) ≤ 1 := by
  let Z := (symmSpace a η J).map (L.mkQ.compRight K)
  have dim : finrank K (P3 K) = finrank K (V K ⧸ L) := by
    have h := L.finrank_quotient_add_finrank
    rw [dL, show finrank K (V K) = 4 by simp [V]] at h
    rw [show finrank K (P3 K) = 3 by simp [P3]]
    omega
  refine finrank_right_le_one_of_nonsingular_bilinear (K:=K) (U:=↥Z) (T:=P3 K) (V:=V K ⧸ L) dim Z.subtype.flip ?_
  rintro u ⟨_,T,hT,rfl⟩ z
  rcases P.symm_rigid L dL kill hT z with e|e
  · exact .inl e
  · exact .inr (Subtype.ext e)

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.mod_line

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}



theorem narrow_kernel {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] (A : X →ₗ[K] Y)
    {D : Submodule K Y} (lo : 2 ≤ finrank K X)
    (hi : finrank K D ≤ 1) (sub : ∀ x, A x ∈ D) : ∃ x, x ≠ 0 ∧ A x = 0 := by
  have h : A.range ≤ D := by rintro _ ⟨x,rfl⟩;exact sub x
  have h' := (Submodule.finrank_mono h).trans hi
  have n : A.ker ≠ ⊥ := by
    intro e
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp e)] at h'
    omega
  obtain ⟨u,hu,un⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨u,un,hu⟩

theorem line_lift [IsAlgClosed K] (P : Panel a η S f c J R)
    (L : Submodule K (V K)) (dL : finrank K L = 1)
    (kill : ∀ u, L ≤ (viewAt a η J u).ker) :
    ∃ d : D3 (a.rescale c) η J, d ≠ 0 ∧ ∀ u x, x ᵥ* first (a.rescale c) η J d u ∈ L := by
  have hi := P.mod_line L dL kill
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one f (P.box.data.win.center _ P.hf).1
  rw [dotProduct_comm] at hx
  obtain ⟨d,dn,dx⟩ := narrow_kernel
    ((L.mkQ.compRight K).comp ((slice (a.rescale c) η J).flip x)) P.first_big hi
    (fun d => ⟨_,symm d x,rfl⟩)
  let A := (L.mkQ.compRight K).comp (slice (a.rescale c) η J d)
  change A x = 0 at dx
  obtain ⟨u,un,du⟩ := narrow_kernel (A.comp J.vecMulLinear)
    (by simp) hi (fun v => ⟨_,symm d _,rfl⟩)
  have rows_zero : ∀ v, A (J.vecMulLinear v) = 0 := by
    intro v
    apply (P.symm_rigid L dL kill (symm d (J.vecMulLinear v)) (u:=u) ?_).resolve_left un
    change L.mkQ (slice (a.rescale c) η J d (v ᵥ* J) u) = 0
    rw [slice_eq,reciprocity _ _ _ P.rd.core.hη,← slice_eq]
    exact DFunLike.congr_fun du v
  refine ⟨d,dn,?_⟩
  intro v y
  have mem : y - (f ⬝ᵥ y) • x ∈ coordinateHyperplane f := by
    change f ⬝ᵥ (y - (f ⬝ᵥ y) • x) = 0
    rw [dotProduct_sub,dotProduct_smul,hx,smul_eq_mul,mul_one,sub_self]
  obtain ⟨w,hw⟩ := P.image.ge mem
  have h := rows_zero w
  rw [hw,map_sub,map_smul,dx,smul_zero,sub_zero] at h
  apply (Submodule.Quotient.mk_eq_zero L).mp
  rw [← slice_eq]
  exact DFunLike.congr_fun h v

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.line_lift

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}



theorem word_exists [IsAlgClosed K] (P : Panel a η S f c J R)
    (bn : b ≠ 0) (all : ∀ u, response a η u b = 0) :
    ∃ y : I → K, y ≠ 0 ∧ ∀ v, f ⬝ᵥ v = 0 → words a η v * y ∈ Fixed.code a b := by
  obtain ⟨d,dn,hs⟩ := P.line_lift (Submodule.span K {b}) (finrank_span_singleton bn)
    (fun u => Submodule.span_le.mpr <| by rintro _ (rfl : _ = b); exact all _)
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one b bn
  rw [dotProduct_comm] at hx
  let y := (coordinateScale c).symm ((coordinateScale c).symm d.val)
  have twice : coordinateScale c (coordinateScale c y) = d.val := by simp [y]
  refine ⟨y,fun e => dn (Subtype.ext ?_),?_⟩
  · rw [← twice,e,map_zero,map_zero]
    rfl
  intro v hv
  obtain ⟨u,rfl⟩ := P.image.ge (show v ∈ coordinateHyperplane f from hv)
  let C := first (a.rescale c) η J d u
  have eq : C = vecMulVec (C *ᵥ x) b := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro z
    rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMulVec,dotProduct_mulVec]
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hs u z)
    change k • b = z ᵥ* C at hk
    rw [← hk,smul_dotProduct,hx,smul_eq_mul,mul_one]
  refine ⟨C *ᵥ x,?_⟩
  change a.toCoefficients.gamma (vecMulVec (C *ᵥ x) b) = words a η (u ᵥ* J) * y
  rw [← eq]
  apply (coordinateScale c).injective
  have eq2 : (a.toCoefficients.rescale c).gamma C = words (a.rescale c) η (u ᵥ* J) * d.val :=
    gamma_first _ _ _ d u
  rw [Coefficients.gamma_rescale,LinearMap.comp_apply,LinearEquiv.coe_coe] at eq2
  rw [eq2,
    mul_comm (words a η _),← coordinateScale_mul,mul_comm (coordinateScale c y),
    ← rescale_product a η c,twice]


end
end Length39.WideFour.Panel


namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


open WideFour

theorem no_fixed_row [IsAlgClosed K] (B : WideFour.Box a η S) (b : V K) (bn : b ≠ 0)
    (all : ∀ u, response a η u b = 0) : False := by
  obtain ⟨U,op,ne,pair⟩ := pair_open B.data.win.prep
  apply Fixed.no_fixed B bn (S ∩ U) (B.data.win.line.inter op)
    (meet_open _ _ B.data.win.line op B.data.win.live ne)
  rintro f ⟨hf,hu⟩
  obtain ⟨fn,c,J,R,_,rd,_⟩ := B.data.win.center f hf
  exact ⟨fn,Panel.word_exists (c:=c) (R:=R) (J:=J) ⟨B,hf,pair f hu,rd⟩ bn all⟩

end
end Length39
#print axioms Length39.no_fixed_row
