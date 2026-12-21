module

public import Refined40
public import PencilCollapse
public import PhysicalRow40

@[expose] public section

namespace Length39.Small.LiftSix
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable {Z : Submodule K (M4 K)} {J : Chart K} {R : Test K}
variable {f x y z : V K} {d e : RowMap K} {C : M4 K}

/-- The skew part of the row pairing for each full test. -/
def skew (D : End K (V K)) (C : M4 K) (x y : V K) :=
  D (x ᵥ* C) ⬝ᵥ y - D (y ᵥ* C) ⬝ᵥ x

/-- Wedge the skew pairings with the normal, so the equations depend
linearly on the hyperplane parameter. -/
def wedge (Z : Submodule K (M4 K)) :
    V K →ₗ[K] End K (V K) →ₗ[K] (Z → V K → V K → V K → K) where
  toFun f :=
    { toFun D C x y z := (f ⬝ᵥ x) * skew D C.val y z + (f ⬝ᵥ y) * skew D C.val z x +
        (f ⬝ᵥ z) * skew D C.val x y
      map_add' := by
        intro A B; funext C x y z
        simp only [skew,LinearMap.add_apply,Pi.add_apply,add_dotProduct]; ring
      map_smul' := by
        intro t A; funext C x y z
        simp only [skew,LinearMap.smul_apply,Pi.smul_apply,smul_dotProduct,smul_eq_mul,
          RingHom.id_apply]; ring }
  map_add' := by
    intro f g; apply LinearMap.ext;intro D;funext C x y z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,add_dotProduct];ring
  map_smul' := by
    intro t f;apply LinearMap.ext;intro D;funext C x y z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,
      smul_dotProduct,smul_eq_mul,RingHom.id_apply];ring

def Generic (Z : Submodule K (M4 K)) (f : V K) : Prop :=
  ∀ g : V K, finrank K (wedge Z g).range ≤ finrank K (wedge Z f).range

theorem some_generic (Z : Submodule K (M4 K)) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧ ∀ f ∈ S, Generic Z f := by
  classical
  have ex : ∃ n, ∃ f, finrank K (wedge Z f).ker = n := ⟨_,0,rfl⟩
  obtain ⟨x,hx⟩ := Nat.find_spec ex
  refine ⟨_,kernel_open (wedge Z) (Nat.find ex),⟨x,hx.le⟩,?_⟩
  intro f hf g
  have le := Nat.find_min' ex (show ∃ f, finrank K (wedge Z f).ker = finrank K (wedge Z g).ker from
    ⟨g,rfl⟩)
  change finrank K (wedge Z f).ker ≤ Nat.find ex at hf
  have h := (wedge Z f).finrank_range_add_finrank_ker
  have k := (wedge Z g).finrank_range_add_finrank_ker
  omega

end
end Length39.Small.LiftSix

namespace Length39.Small.LiftSix
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable {Z : Submodule K (M4 K)} {J : Chart K} {R : Test K}
variable {f x y z : V K} {d e : RowMap K} {C : M4 K}

theorem in_kernel (fn : f ≠ 0) (D : End K (V K))
    (sym : ∀ C ∈ Z, ∀ x y : V K, f ⬝ᵥ x = 0 → f ⬝ᵥ y = 0 →
      D (x ᵥ* C) ⬝ᵥ y = D (y ᵥ* C) ⬝ᵥ x) :
    wedge Z f D = 0 := by
  obtain ⟨u,h⟩ := exists_dotProduct_eq_one _ fn
  have hu := (dotProduct_comm f u).trans h
  have cut (x : V K) : f ⬝ᵥ (x - (f ⬝ᵥ x) • u) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self]
  funext C x y z
  have eq (a b : V K) := sym C.val C.property _ _ (cut a) (cut b)
  simp only [sub_vecMul,smul_vecMul,map_sub,map_smul,sub_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at eq
  change (f ⬝ᵥ x) * skew D C.val y z + (f ⬝ᵥ y) * skew D C.val z x +
    (f ⬝ᵥ z) * skew D C.val x y = 0
  unfold skew
  linear_combination (f ⬝ᵥ x) * eq y z + (f ⬝ᵥ y) * eq z x + (f ⬝ᵥ z) * eq x y

def Fits (Z : Submodule K (M4 K)) (J : Chart K) (d : RowMap K) : Prop :=
  ∀ C ∈ Z, ∀ u v : P3 K, d (u ᵥ* (J*C)) ⬝ᵥ v = d (v ᵥ* (J*C)) ⬝ᵥ u

def extend (R : Test K) (d : RowMap K) : End K (V K) := R.mulVecLin.comp d

theorem dot_extend (right : J * R = 1) (d : RowMap K) (x : V K) (u : P3 K) :
    extend R d x ⬝ᵥ (u ᵥ* J) = d x ⬝ᵥ u := by
  change (R *ᵥ d x) ⬝ᵥ _ = _
  rw [dotProduct_comm,← dotProduct_mulVec,mulVec_mulVec,right,one_mulVec,dotProduct_comm]

theorem Fits.kernel (h : Fits Z J d) (fn : f ≠ 0) (right : J * R = 1) (jf : J *ᵥ f = 0) :
    wedge Z f (extend R d) = 0 := by
  apply in_kernel fn
  intro C hc x y hx hy
  have e := chart_image f fn J R right jf
  obtain ⟨u,rfl⟩ := e.ge (show x ∈ coordinateHyperplane f from hx)
  obtain ⟨v,rfl⟩ := e.ge (show y ∈ coordinateHyperplane f from hy)
  rw [vecMulLinear_apply,vecMulLinear_apply,dot_extend right,dot_extend right,
    vecMul_vecMul,vecMul_vecMul]
  exact h _ hc _ _

end
end Length39.Small.LiftSix

namespace Length39.Small.LiftSix
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable {Z : Submodule K (M4 K)} {J : Chart K} {R : Test K}
variable {f x y z : V K} {d e : RowMap K} {C : M4 K}

structure Window (Z : Submodule K (M4 K)) (f : V K) (J : Chart K) (R : Test K) : Prop where
  fn : f ≠ 0
  right : J * R = 1
  jf : J *ᵥ f = 0
  gen : Generic Z f

namespace Window
variable [Infinite K] (A : Window Z f J R)
include A

theorem kill (hd : Fits Z J d) (hc : C ∈ Z)
    (low : finrank K (J*C).vecMulLinear.range ≤ 1)
    (u₀ : P3 K) (off : J*C = 0 ∨ u₀ ᵥ* (J*C) ≠ 0)
    (u : P3 K) (hu : u ᵥ* (J*C) = 0) (x : V K) :
    d (x ᵥ* C) ⬝ᵥ u = 0 := by
  obtain ⟨v,q,hv,_,uq,vq⟩ := find_move (J*C) low u₀ off u
  let g := R *ᵥ q
  have hi (t : K) : finrank K (wedge Z g - t • wedge Z f).range ≤ finrank K (wedge Z f).range := by
    rw [← map_smul,← map_sub]
    exact A.gen _
  obtain ⟨D,hD⟩ := Small.tangent _ _ hi _ (hd.kernel A.fn A.right A.jf)
  let U := u ᵥ* J
  let W := v ᵥ* J
  have fy (w : P3 K) : f ⬝ᵥ (w ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,A.jf,dotProduct_zero]
  have gy (w : P3 K) : g ⬝ᵥ (w ᵥ* J) = w ⬝ᵥ q := by
    rw [dotProduct_comm,← dotProduct_mulVec]
    unfold g
    rw [mulVec_mulVec,A.right,one_mulVec]
  have h := congrFun (congrFun (congrFun (congrFun hD ⟨C,hc⟩) U) W) x
  change (f ⬝ᵥ U) * skew D C W x + (f ⬝ᵥ W) * skew D C x U +
    (f ⬝ᵥ x) * skew D C U W =
    (g ⬝ᵥ U) * skew (extend R d) C W x + (g ⬝ᵥ W) * skew (extend R d) C x U +
    (g ⬝ᵥ x) * skew (extend R d) C U W at h
  unfold U W skew at h
  simp only [fy,gy,vecMul_vecMul,hu,hv,map_zero,zero_dotProduct,sub_zero,zero_mul,
    mul_zero,add_zero,zero_add,uq,dot_extend A.right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left vq

end Window
end
end Length39.Small.LiftSix

namespace Length39.Small.LiftSix
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable {Z : Submodule K (M4 K)} {J : Chart K} {R : Test K}
variable {f x y z : V K} {d e : RowMap K} {C : M4 K}

namespace Window
variable [Infinite K] (A : Window Z f J R)
include A

theorem line (hd : Fits Z J d) (C : M4 K) (hc : C ∈ Z)
    (p : P3 K) (q : V K) (qn : q ≠ 0) (h : J*C = vecMulVec p q)
    (u₀ : P3 K) (off : u₀ ⬝ᵥ p ≠ 0) (x : V K) :
    ∃ s : K, d (x ᵥ* C) = s • p := by
  have small : (J*C).vecMulLinear.range ≤ Submodule.span K {q} := by
    rintro _ ⟨u,rfl⟩
    rw [vecMulLinear_apply,h,vecMul_vecMulVec]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have low := (Submodule.finrank_mono small).trans_eq (finrank_span_singleton qn)
  have good : u₀ ᵥ* (J*C) ≠ 0 := by
    rw [h,vecMul_vecMulVec]
    exact smul_ne_zero off qn
  let r := d (x ᵥ* C)
  have mem : r ∈ Submodule.span K {p} := by
    by_contra no
    obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem no
    let u := (dotProductEquiv K (Fin 3)).symm L
    have eq (v : P3 K) : u ⬝ᵥ v = L v :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply L) v
    have hp : u ⬝ᵥ p = 0 := by rw [eq];exact hL (Submodule.subset_span (by simp))
    have hu : u ᵥ* (J*C) = 0 := by rw [h,vecMul_vecMulVec,hp,zero_smul]
    apply hn
    rw [← eq,dotProduct_comm]
    exact A.kill hd hc low u₀ (Or.inr good) u hu x
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨c,eq.symm⟩


theorem collapse (B : Blocks d e) (dim : finrank K Z = 6)
    (full : ∀ h : Chart K, h ∈ Z.map (mulLeftLinearMap (Fin 4) K J) →
      Blocks.regular (d:=d) (e:=e) h)
    (size : finrank K (Z.map (mulLeftLinearMap (Fin 4) K J)) = 6)
    (r : V K) : ∃ u : P3 K, ∀ C ∈ Z, (r-u ᵥ* J) ᵥ* C = 0 := by
  let u₀ : P3 K := Pi.single 0 1
  have u₀n : u₀ ≠ 0 := fun eq => by simpa [u₀] using congrFun eq 0
  have reg (C : M4 K) (hc : C ∈ Z) : Blocks.regular (d:=d) (e:=e) (J*C) :=
    full _ ⟨C,hc,rfl⟩
  have hd : Fits Z J d := fun C hc => (reg C hc).1
  have he : Fits Z J e := fun C hc => (reg C hc).2
  let rd := (mulLeftLinearMap (Fin 4) K J).domRestrict Z
  have inj : Function.Injective rd := by
    apply LinearMap.ker_eq_bot.mp
    have h := rd.finrank_range_add_finrank_ker
    rw [show rd.range = _ from LinearMap.range_domRestrict _ _,size,dim] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  let T := B.samples.comp rd
  have ti : Function.Injective T := by
    intro X Y h
    exact inj (B.sample_ext _ _ (reg _ X.property) (reg _ Y.property) h)
  have onto : Function.Bijective T := by
    refine ⟨ti,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
    rw [LinearMap.finrank_range_of_inj ti,dim]
    simp [Square39.Six]
  let E := LinearEquiv.ofBijective T onto
  let L := (Z).subtype.comp E.symm.toLinearMap
  let S := {t : K | u₀ ⬝ᵥ B.p t ≠ 0}
  have inf : S.Infinite := B.many u₀ u₀n
  have mem (v : Square39.Six K) : L v ∈ Z := (E.symm v).property
  have curve (t : K) : J*L (Square39.moments 6 t) = vecMulVec (B.p t) (B.c t) :=
    B.curve _ (reg _ (mem (Square39.moments 6 t))) t (E.apply_symm_apply (Square39.moments 6 t))
  let g := (vecMulBilin K K r).comp L
  have prop (t : K) (ht : t ∈ S) : ∃ s : K, g (Square39.moments 6 t) = s • B.c t :=
    B.same_line _ _
      (A.line hd _ (mem _) _ _ (B.cn t) (curve t) u₀ ht r)
      (A.line he _ (mem _) _ _ (B.cn t) (curve t) u₀ ht r)
  obtain ⟨u,hu⟩ := B.proportional S inf g prop
  let f := (vecMulBilin K K (r-u ᵥ* J)).comp L
  have zero (t : K) (ht : t ∈ S) : f (Square39.moments 6 t) = 0 := by
    change (r-u ᵥ* J) ᵥ* L (Square39.moments 6 t) = 0
    rw [sub_vecMul,vecMul_vecMul,curve,vecMul_vecMulVec,sub_eq_zero]
    exact hu t ht
  refine ⟨u,?_⟩
  intro C hc
  have all := Blocks.vanish S inf f zero (E ⟨C,hc⟩)
  change (r-u ᵥ* J) ᵥ* (E.symm (E ⟨C,hc⟩)).val = 0 at all
  rwa [LinearEquiv.symm_apply_apply] at all


end Window
end
end Length39.Small.LiftSix

namespace Length39.Small.LiftSix
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable {Z : Submodule K (M4 K)} {J : Chart K} {R : Test K}
variable {f x y z : V K} {d e : RowMap K} {C : M4 K}

variable {I : Type*} [Fintype I] {a : Square K I} {η : V K}

open Square39.Full in
theorem no_common (p : Prepared a η) (hr : Fintype.card I = 39)
    (sub : Z ≤ tensorSpace a η) (dt : finrank K Z = 6) (u : V K) (un : u ≠ 0)
    (zero : ∀ C ∈ Z, u ᵥ* C = 0) : False := by
  let G := Full.space a η
  let g := (onRow u).domRestrict G
  let _ : AddCommGroup G := Submodule.addCommGroup (R := K) (M := Full.PhysMap K) G
  have rang : g.range = ⊤ := (LinearMap.range_domRestrict _ _).trans (all_rows p u un)
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥G) (V₂ := M4 K) g
  rw [rang,finrank_top,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at dim
  have cap := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at cap
  have top : finrank K G ≤ 39 := cap.trans hr.le
  have lo : 12 + 3 * finrank K Z ≤ finrank K (g.ker.map G.subtype) := by
    have eq : ((Full.rowEval u).domRestrict Z).ker = ⊤ := by
      apply top_unique
      intro X _
      exact zero _ X.property
    have h := Full.row_sep_lower η u Z (g.ker.map G.subtype) p.hη (by
      intro C hc
      refine ⟨⟨_,a.trace_separable_mem_physicalContractionSpan η C⟩,?_,rfl⟩
      change onRow u (separableMap matrixTracePairing η C) = 0
      rw [Full.sep_row,hc,vecMulVec_zero]) (by
      intro C hm hc θ
      refine ⟨⟨_,(Submodule.mem_iInf _).mp (sub hm) θ⟩,?_,rfl⟩
      change onRow u (separableMap matrixTracePairing θ C) = 0
      rw [Full.sep_row,hc,vecMulVec_zero])
    rwa [eq,finrank_top] at h
  rw [Submodule.finrank_map_subtype_eq] at lo
  omega

end
end Length39.Small.LiftSix

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}

theorem no_lift_six [IsAlgClosed K] (A : Data a η S n) (six : finrank K (Rank344.Phys a η) = 6)
    (lift : ∀ T : Set (V K), OpenLine K T → T.Nonempty → ∃ f ∈ S ∩ T, ∃ c J R,
      Refined (a.rescale c) η J R f n ∧ ∃ D E : ColMap K, two_regular D E ∧
        ∀ X ∈ starImage a η J, Blocks.regular (d:=transposeColumn D) (e:=transposeColumn E) X) :
    False := by
  obtain ⟨T,op,ne,good⟩ := LiftSix.some_generic (Rank344.Phys a η)
  obtain ⟨f,⟨_,ft⟩,c,J,R,G,D,E,reg,all⟩ := lift T op ne
  have W : LiftSix.Window (Rank344.Phys a η) f J R :=
    ⟨G.fn,G.rd.core.hR,G.rd.hf,good f ft⟩
  have inj := G.toGood.star_injective (by rw [← Rank344.dim_phys,phys_scale,six]; decide)
  rw [phys_scale] at inj
  have size : finrank K (starImage a η J) = 6 := by
    unfold starImage
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,six]
  obtain ⟨B⟩ := canonical_blocks D E reg
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ G.fn
  obtain ⟨u,hu⟩ := W.collapse B six all size r
  have sub : Rank344.Phys a η ≤ tensorSpace a η := by
    intro C hc
    exact (Submodule.mem_iInf _).mpr (fun θ =>
      a.conductorPhysicalSpace_separable_mem η A.win.prep.hη Set.univ (by intros; trivial) C hc θ)
  have nz : r - u ᵥ* J ≠ 0 := by
    intro z
    rw [sub_eq_zero.mp z,← dotProduct_mulVec,G.rd.hf,dotProduct_zero] at hr
    exact zero_ne_one hr
  exact LiftSix.no_common A.win.prep A.size sub six _ nz hu

end
end Length39.Small
#print axioms Length39.Small.no_lift_six
