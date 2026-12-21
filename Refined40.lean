module

public import SmallGap40
public import SupportedOne40

@[expose] public section

/-! A six-dimensional space filling each row needs more than two
extra dimensions to accommodate a moving restriction kernel. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K]
section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem compress_quotient (W T : Submodule K X) (cap : finrank K W ≤ 32)
    (low : 30 ≤ finrank K ↥(W ⊓ T : Submodule K X))
    (L : P3 K →ₗ[K] X) (into : ∀ l, L l ∈ W ⊔ T) :
    (∃ l : P3 K, l ≠ 0 ∧ L l ∈ T) ∧
    (finrank K (T.mkQ.comp L).ker ≤ 1 → ∀ Q ∈ W, ∃ l, Q - L l ∈ T) := by
  let F := T.mkQ.domRestrict W
  have eq : F.ker.map W.subtype = W ⊓ T := by
    ext x
    constructor
    · rintro ⟨w,h,rfl⟩
      exact ⟨w.property,(Submodule.Quotient.mk_eq_zero T).mp h⟩
    rintro ⟨hw,ht⟩
    exact ⟨⟨x,hw⟩,(Submodule.Quotient.mk_eq_zero T).mpr ht,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq] at low
  have d := F.finrank_range_add_finrank_ker
  let g := T.mkQ.comp L
  have sub : g.range ≤ F.range := by
    rintro _ ⟨l,rfl⟩
    obtain ⟨y,hy,t,ht,h⟩ := Submodule.mem_sup.mp (into l)
    refine ⟨⟨y,hy⟩,?_⟩
    change T.mkQ y = T.mkQ (L l)
    rw [← h,map_add,show T.mkQ t = 0 from (Submodule.Quotient.mk_eq_zero T).mpr ht,add_zero]
  have b := Submodule.finrank_mono sub
  have u := g.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at u
  refine ⟨?_,?_⟩
  · obtain ⟨l,hl,ln⟩ := g.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    exact ⟨l,ln,(Submodule.Quotient.mk_eq_zero T).mp hl⟩
  intro small Q hQ
  change finrank K g.ker ≤ 1 at small
  have same := Submodule.eq_of_le_of_finrank_le sub (by omega)
  obtain ⟨l,hl⟩ := same.ge (show T.mkQ Q ∈ F.range from ⟨⟨Q,hQ⟩,rfl⟩)
  refine ⟨l,(Submodule.Quotient.mk_eq_zero T).mp ?_⟩
  change T.mkQ (Q-L l) = 0
  rw [map_sub,show T.mkQ (L l) = T.mkQ Q from hl,sub_self]
end



variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K}

abbrev quietRows (a : Square K I) (η : V K) (J : Chart K) (H : Submodule K (Chart K)) :=
  coordinateHyperplane η ⊓ ⨅ i, (rowStrip H (evaluatedAt a η J i)).comap (a.V i).vecMulLinear

theorem quiet_rank [IsAlgClosed K] (fr : Frame a η J R) (thin : Thin a η)
    (H : Submodule K (Chart K)) (dh : finrank K H = 6) (full : fills H) :
    finrank K (quietRows a η J H) ≤ 1 := by
  let X := quietRows a η J H
  by_contra! big
  change 1 < finrank K X at big
  obtain ⟨x,hx,xn⟩ := X.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have out : ¬ X ≤ Submodule.span K {x} := by
    intro sub
    have cap := Submodule.finrank_mono sub
    rw [finrank_span_singleton xn] at cap
    omega
  obtain ⟨y,hy,yn⟩ := Set.not_subset.mp out
  let U := Submodule.span K {x} ⊔ Submodule.span K {y}
  have uX : U ≤ X := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  have du : finrank K U = 2 := by
    unfold U
    rw [Submodule.finrank_sup_span_singleton yn,finrank_span_singleton xn]
  apply thin U du (uX.trans inf_le_left)
  intro i
  have image : U.map (a.V i).vecMulLinear ≤ rowStrip H (evaluatedAt a η J i) := by
    rintro _ ⟨t,ht,rfl⟩
    exact (Submodule.mem_iInf _).mp (uX ht).2 i
  have lim := (Submodule.finrank_mono image).trans
    (rowStrip_dim H dh full _ (label_ne fr.h1 i))
  rw [← LinearMap.range_domRestrict] at lim
  let R := (a.V i).vecMulLinear.domRestrict U
  have eq : finrank K R.range + finrank K R.ker = finrank K U := R.finrank_range_add_finrank_ker
  change finrank K R.range ≤ 1 at lim
  obtain ⟨x,hx,xn⟩ := R.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  exact Submodule.ne_bot_iff _ |>.mpr ⟨x.val,⟨x.property,hx⟩,fun e => xn (Subtype.ext e)⟩

abbrev carriedOn (D : Submodule K (V K)) (H : Submodule K (Chart K)) :=
  ⨅ z : D, H.comap (readChart z.val)

theorem no_plane_motion [IsAlgClosed K] (fr : Frame a η J R)
    (H : Submodule K (Chart K)) (dh : finrank K H = 6) (full : fills H)
    (into : ∀ C ∈ H, ∀ θ : V K, separableMap matrixTracePairing θ C ∈ restricted a η J)
    (cap : finrank K (restricted a η J) ≤ 32)
    (D : Submodule K (V K)) (sub : D ≤ coordinateHyperplane η) (dd : finrank K D = 2)
    (dis : Disjoint D (quietRows a η J H))
    (L : P3 K →ₗ[K] Rank38.PhysMap K) (land : ∀ l, L l ∈ restricted a η J ⊔ carriedOn D H)
    (A : M4 K) (read : ∀ l z, readChart z (L l) = vecMulVec l (z ᵥ* A)) :
    ∀ z ∈ D, z ᵥ* A = 0 := by
  let T := carriedOn D H
  have low := carried_lower fr H into
  rw [dh] at low
  have le : carried η H ≤ T := by
    intro Q hQ
    apply (Submodule.mem_iInf _).mpr
    exact fun z => carried_read H hQ z.val (sub z.property)
  obtain ⟨⟨l,ln,hl⟩,cover⟩ := compress_quotient (X:=Rank38.PhysMap K)
    (restricted a η J) T cap (low.trans (Submodule.finrank_mono (inf_le_inf_left _ le))) L land
  have mem (Q) (hQ : Q ∈ T) (z) (hz : z ∈ D) : readChart z Q ∈ H :=
    (Submodule.mem_iInf _).mp hQ ⟨z,hz⟩
  have small : D.map A.vecMulLinear ≤ rowStrip H l := by
    rintro _ ⟨y,hy,rfl⟩
    have h := mem _ hl y hy
    rw [read] at h
    exact h
  intro z hz
  by_contra zn
  have lowker : (T.mkQ.comp L).ker ≤ colStrip H (z ᵥ* A) := by
    intro v hv
    have h := mem (L v) ((Submodule.Quotient.mk_eq_zero T).mp hv) z hz
    rw [read] at h
    exact h
  have sur := cover ((Submodule.finrank_mono lowker).trans (colStrip_dim H dh full _ zn))
  have lim := (Submodule.finrank_mono small).trans (rowStrip_dim H dh full _ ln)
  rw [← LinearMap.range_domRestrict] at lim
  let g := A.vecMulLinear.domRestrict D
  have eq : finrank K g.range + finrank K g.ker = finrank K D := g.finrank_range_add_finrank_ker
  change finrank K g.range ≤ 1 at lim
  obtain ⟨x,hx,xn⟩ := g.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  apply xn
  apply Subtype.ext
  apply Submodule.disjoint_def.mp dis x.val x.property
  refine ⟨sub x.property,(Submodule.mem_iInf _).mpr ?_⟩
  intro i
  obtain ⟨w,hw⟩ := sur _ (Rank38.member a η J i)
  have h := mem _ hw x.val x.property
  rw [map_sub,read_generator,read,show x.val ᵥ* A = 0 from hx,
    show vecMulVec w (0 : V K) = 0 by ext; simp [vecMulVec_apply],sub_zero] at h
  exact h

end
end Length39.Small

#print axioms Length39.Small.no_plane_motion



/-! Varying the centre while allowing one prescribed output line.
The best rank is achieved on an open set in each parameter. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K]

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

theorem affine_kernel_open (Q : V K → X →ₗ[K] Y)
    (aff : ∀ x y, ∃ B, ∀ t : K, Q (x+t • y) = Q x + t • B)
    (n : ℕ) : OpenLine K {u | finrank K (Q u).ker ≤ n} := by
  intro x hx y
  obtain ⟨B,e⟩ := aff x y
  let P : (K × K) →ₗ[K] X →ₗ[K] Y :=
    ((LinearMap.fst K K K).smulRight (Q x)) + ((LinearMap.snd K K K).smulRight B)
  have h (t : K) : P ((1,0) + t • (0,1)) = Q (x+t • y) := by simp [P,e]
  have h0 : P (1,0) = Q x := by simp [P]
  have op := kernel_open P n (1,0) (by change finrank K (P (1,0)).ker ≤ n; rwa [h0]) (0,1)
  apply op.subset
  intro t ht
  change ¬ finrank K (P ((1,0) + t • (0,1))).ker ≤ n
  rw [h]
  exact ht
end

variable (W : Submodule K (Full.PhysMap K))

def added (θ : V K) : (W × M4 K) →ₗ[K] Full.PhysMap K :=
  (W.subtype.comp (LinearMap.fst K _ _)) +
    (separableMap matrixTracePairing θ).comp (LinearMap.snd K _ _)

def jointChart (θ : V K) :
    Chart K →ₗ[K] (W × M4 K) →ₗ[K] Rank38.PhysMap K where
  toFun J := (restrictMap J).comp (added W θ)
  map_add' := by
    intro J B
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro T
    change added W θ x (T*(J+B)) = added W θ x (T*J) + added W θ x (T*B)
    rw [Matrix.mul_add,map_add]
  map_smul' := by
    intro c J
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro T
    change added W θ x (T*(c • J)) = c • added W θ x (T*J)
    rw [Matrix.mul_smul,map_smul]

def JointMax (θ : V K) (J : Chart K) : Prop :=
  ∀ B : Chart K, finrank K (jointChart W θ J).ker ≤ finrank K (jointChart W θ B).ker

theorem joint_open (J : Chart K) (n : ℕ) :
    OpenLine K {θ | finrank K (jointChart W θ J).ker ≤ n} := by
  apply affine_kernel_open (X:=↥W × M4 K) (Y:=Rank38.PhysMap K)
  intro x y
  refine ⟨(restrictMap J).comp ((separableMap matrixTracePairing y).comp
    (LinearMap.snd K (↥W) (M4 K))),?_⟩
  intro t
  apply LinearMap.ext
  rintro ⟨Q,C⟩
  change restrictMap J (Q.val + separableMap matrixTracePairing (x+t • y) C) =
    restrictMap J (Q.val + separableMap matrixTracePairing x C) +
      t • restrictMap J (separableMap matrixTracePairing y C)
  have h : separableMap matrixTracePairing (x+t • y) C =
      separableMap matrixTracePairing x C + t • separableMap matrixTracePairing y C := by
    apply LinearMap.ext
    intro X
    change matrixTracePairing C X • (x+t • y) =
      matrixTracePairing C X • x + t • (matrixTracePairing C X • y)
    rw [smul_add,smul_comm _ t]
  rw [h,← add_assoc,map_add,map_smul]

theorem joint_compare (θ : V K) (J B : Chart K) (R : Test K) (g : V K)
    (hf : B *ᵥ g = 0) (ker : J.mulVecLin.ker = Submodule.span K {g}) (hR : J*R = 1) :
    (jointChart W θ J).ker ≤ (jointChart W θ B).ker := by
  have eq : B = B*R*J := by
    have em (x : V K) : x - R *ᵥ (J *ᵥ x) ∈ Submodule.span K {g} := by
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
  change added W θ Q (T*B) = 0
  conv_lhs => rw [eq,← Matrix.mul_assoc]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hQ) (T*(B*R))


def JointOpen (J : Chart K) : Prop :=
  ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ θ ∈ T, JointMax W θ J

theorem choose_joint :
    ∃ U : Set (V K), OpenLine K U ∧ U.Nonempty ∧
      ∀ g ∈ U, ∀ J : Chart K, ∀ R : Test K, J.mulVecLin.ker = Submodule.span K {g} →
        J*R = 1 → JointOpen W J := by
  classical
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=Full.PhysMap K) W
  have ex : ∃ m : ℕ, ∃ θ B, finrank K (jointChart W θ B).ker = m := ⟨_,0,0,rfl⟩
  let m := Nat.find ex
  obtain ⟨θ,B,hB⟩ := Nat.find_spec ex
  have hk : B.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,xn⟩ := B.mulVecLin.ker.ne_bot_iff.mp hk
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ xn
  let T := (jointChart W θ).comp (varyChart B r)
  have atx : varyChart B r x = B := by
    change (r ⬝ᵥ x) • B - vecMulVec (B *ᵥ x) r = B
    rw [hr,show B *ᵥ x = 0 from hx,one_smul,zero_vecMulVec,sub_zero]
  refine ⟨_,kernel_open (X:=↥W × M4 K) (Y:=Rank38.PhysMap K) T m,⟨x,?_⟩,?_⟩
  · change finrank K (jointChart W θ (varyChart B r x)).ker ≤ m
    rw [atx]
    exact hB.le
  intro g hg J R ker hR
  have good := (Submodule.finrank_mono
    (joint_compare W θ J _ R g (varies_zero B r g) ker hR)).trans hg
  exact ⟨_,joint_open W J m,⟨θ,good⟩,fun y hy C =>
    le_trans hy (Nat.find_min' ex ⟨y,C,rfl⟩)⟩

theorem JointMax.moves [Infinite K] {θ : V K} {J : Chart K} (mx : JointMax W θ J)
    (x : W × M4 K) (zero : restrictMap J (added W θ x) = 0) (B : Chart K) :
    restrictMap B (added W θ x) ∈ (jointChart W θ J).range := by
  refine tangent (X:=↥W × M4 K) (Y:=Rank38.PhysMap K) (jointChart W θ J)
    (jointChart W θ B) ?_ x zero
  intro t
  rw [← map_smul,← map_sub (jointChart W θ) B (t • J)]
  have hi := mx (B-t • J)
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K)
    (V:=↥W × M4 K) (V₂:=Rank38.PhysMap K) (jointChart W θ J)
  have d' := LinearMap.finrank_range_add_finrank_ker (K:=K)
    (V:=↥W × M4 K) (V₂:=Rank38.PhysMap K) (jointChart W θ (B-t • J))
  omega

end
end Length39.Small

#print axioms Length39.Small.choose_joint
#print axioms Length39.Small.JointMax.moves


/-! A projected simple tensor lifts to a simple tensor, for an open
choice of its output factor. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

abbrev fullSep (θ : V K) : M4 K →ₗ[K] Full.PhysMap K := separableMap matrixTracePairing θ
abbrev chartSep (θ : V K) : Chart K →ₗ[K] Rank38.PhysMap K := separableMap matrixTracePairing θ

omit [Fintype I] in
theorem restrict_sep (J : Chart K) (θ : V K) (C : M4 K) :
    restrictMap J (fullSep θ C) = chartSep θ (J*C) := by
  apply LinearMap.ext
  intro X
  funext i
  change separableMap matrixTracePairing θ C (X*J) i =
    separableMap matrixTracePairing θ (J*C) X i
  rw [separableMap_apply,separableMap_apply,matrixTracePairing_apply,matrixTracePairing_apply,
    Matrix.mul_assoc]

def extraPlane (η θ : V K) := coordinateHyperplane η ⊓ coordinateHyperplane θ

omit [Fintype I] in
theorem plane_dim (hn : η ≠ 0) (p θ : V K) (hp : p ∈ coordinateHyperplane η)
    (nz : θ ⬝ᵥ p ≠ 0) : finrank K (extraPlane η θ) = 2 := by
  let F := coordinateHyperplane η
  let φ : Dual K F := (dotProductBilin K K θ).domRestrict F
  have nn : φ ≠ 0 := fun e => nz (DFunLike.congr_fun e ⟨p,hp⟩)
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero nn
  have eq : φ.ker.map F.subtype = extraPlane η θ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,ht⟩
      exact ⟨⟨x,hx⟩,ht,rfl⟩
  have tot : finrank K F = 3 := Nat.add_right_cancel (hyper_dim η hn)
  have ker : finrank K φ.ker = 2 := by omega
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact ker

omit [Fintype I] in
theorem two_lines (p θ : V K) (hp : p ∈ coordinateHyperplane η) (nz : θ ⬝ᵥ p ≠ 0)
    (A : M4 K) (off : ∀ z ∈ extraPlane η θ, z ᵥ* A = 0) :
    ∃ s t : V K, A = vecMulVec η s + vecMulVec θ t := by
  let y := (θ ⬝ᵥ p)⁻¹ • p
  have hy : y ∈ coordinateHyperplane η := Submodule.smul_mem _ _ hp
  have ty : θ ⬝ᵥ y = 1 := by
    unfold y
    rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ nz]
  let t := y ᵥ* A
  have line (z : V K) (hz : z ∈ coordinateHyperplane η) :
      z ᵥ* (A - vecMulVec θ t) = 0 := by
    have mem : z-(θ ⬝ᵥ z) • y ∈ extraPlane η θ := by
      refine ⟨Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hy),?_⟩
      change θ ⬝ᵥ (z-(θ ⬝ᵥ z) • y) = 0
      rw [dotProduct_sub,dotProduct_smul,ty,smul_eq_mul,mul_one,sub_self]
    have h := off _ mem
    rw [sub_vecMul,smul_vecMul] at h
    rw [vecMul_sub,vecMul_vecMulVec,dotProduct_comm z θ]
    exact h
  obtain ⟨s,hs⟩ := lines_only _ line
  exact ⟨s,t,(eq_add_of_sub_eq hs.symm)⟩

variable (W : Submodule K (Full.PhysMap K))

omit [Fintype I] in
theorem joint_land (θ : V K) (H : Submodule K (Chart K)) (J : Chart K) :
    (jointChart W θ J).range ≤ W.map (restrictMap J) ⊔ carriedOn (extraPlane η θ) H := by
  rintro _ ⟨⟨Q,C⟩,rfl⟩
  change restrictMap J (Q.val + fullSep θ C) ∈ _
  rw [map_add,restrict_sep]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem Q.property) ?_
  apply (Submodule.mem_iInf _).mpr
  intro z
  rw [Submodule.mem_comap,chartSep,read_separable,dotProduct_comm,
    show θ ⬝ᵥ z.val = 0 from z.property.2,zero_smul]
  exact H.zero_mem

def moveWith (Q : Full.PhysMap K) (r : V K) : P3 K →ₗ[K] Rank38.PhysMap K where
  toFun l := restrictMap (vecMulVec l r) Q
  map_add' := by
    intro l m
    apply LinearMap.ext
    intro X
    change Q (X*vecMulVec (l+m) r) = Q (X*vecMulVec l r) + Q (X*vecMulVec m r)
    rw [add_vecMulVec,Matrix.mul_add,map_add]
  map_smul' := by
    intro c l
    apply LinearMap.ext
    intro X
    change Q (X*vecMulVec (c • l) r) = c • Q (X*vecMulVec l r)
    rw [smul_vecMulVec,Matrix.mul_smul,map_smul]

structure Six (a : Square K I) (η : V K) (J : Chart K) (R : Test K) (f : V K)
    (H : Submodule K (Chart K)) : Prop where
  fr : Frame a η J R
  hf : J *ᵥ f = 0
  fn : f ≠ 0
  mx : MaxChart a η J
  joint : JointOpen (Full.space a η) J
  thin : Thin a η
  dim : finrank K H = 6
  into : ∀ C ∈ H, ∀ θ : V K, chartSep θ C ∈ restricted a η J
  cap : finrank K (restricted a η J) ≤ 32

namespace Six
variable [IsAlgClosed K] {H : Submodule K (Chart K)} (G : Six a η J R f H)
include G

theorem outside_quiet :
    ∃ p ∈ coordinateHyperplane η, p ≠ 0 ∧ quietRows a η J H ≤ Submodule.span K {p} := by
  let P := quietRows a η J H
  by_cases h : P = ⊥
  · have pos : 1 ≤ finrank K (coordinateHyperplane η) := by have := hyper_dim _ G.fr.hη; omega
    obtain ⟨p,hp,pn⟩ := Submodule.ne_bot_iff _ |>.mp (Submodule.one_le_finrank_iff.mp pos)
    exact ⟨p,hp,pn,h.le.trans bot_le⟩
  obtain ⟨p,hp,pn⟩ := P.ne_bot_iff.mp h
  have low := quiet_rank G.fr G.thin H G.dim (six_fills G.fr H G.dim G.into G.cap)
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hp) (by rw [finrank_span_singleton pn];exact low)
  exact ⟨p,hp.1,pn,eq.ge⟩

theorem split_ker (p θ : V K) (hp : p ∈ coordinateHyperplane η) (nz : θ ⬝ᵥ p ≠ 0)
    (off : quietRows a η J H ≤ Submodule.span K {p}) (mx : JointMax (Full.space a η) θ J)
    (Q : Full.space a η × M4 K) (zero : restrictMap J (added _ θ Q) = 0) :
    ∃ s t : V K, added _ θ Q = fullSep η (vecMulVec f s) + fullSep θ (vecMulVec f t) := by
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ G.fn
  let A := added (Full.space a η) θ Q
  have dis : Disjoint (extraPlane η θ) (quietRows a η J H) := by
    apply Submodule.disjoint_def.mpr
    intro z hz h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (off h)
    have h0 : θ ⬝ᵥ (c • p) = 0 := hz.2
    rw [dotProduct_smul,smul_eq_mul] at h0
    rw [(mul_eq_zero.mp h0).resolve_right nz,zero_smul]
  have land (l : P3 K) : moveWith A r l ∈ restricted a η J ⊔ carriedOn (extraPlane η θ) H :=
    joint_land (Full.space a η) θ H J (mx.moves _ Q zero (vecMulVec l r))
  have vanish := no_plane_motion G.fr H G.dim (six_fills G.fr H G.dim G.into G.cap)
    G.into G.cap (extraPlane η θ) inf_le_left (plane_dim G.fr.hη p θ hp nz) dis
    (moveWith A r) land (Full.onRow r A) (fun l z => read_move z r A l)
  obtain ⟨s,t,hA⟩ := two_lines p θ hp nz _ vanish
  refine ⟨s,t,sub_eq_zero.mp (one_more_row G.hf G.fr.hR r hr _ ?_ ?_)⟩
  · rw [map_sub,zero,map_add,restrict_sep,restrict_sep,mul_vecMulVec,mul_vecMulVec,G.hf,
      zero_vecMulVec,zero_vecMulVec,map_zero,map_zero,zero_add,sub_zero]
  change Full.onRow r (A - (fullSep η (vecMulVec f s) + fullSep θ (vecMulVec f t))) = 0
  rw [map_sub,map_add,fullSep,fullSep,Full.sep_row,Full.sep_row,vecMul_vecMulVec,vecMul_vecMulVec,
    hr,one_smul,one_smul,hA,sub_self]

theorem lifted_line (p θ : V K) (hp : p ∈ coordinateHyperplane η) (nz : θ ⬝ᵥ p ≠ 0)
    (off : quietRows a η J H ≤ Submodule.span K {p}) (mx : JointMax (Full.space a η) θ J)
    (C : Chart K) (hc : C ∈ H) :
    ∃ X : M4 K, J*X = C ∧ fullSep θ X ∈ Full.space a η := by
  obtain ⟨P,hP,h⟩ := G.into C hc θ
  let Y := R*C
  have eq : J*Y = C := by unfold Y; rw [← Matrix.mul_assoc,G.fr.hR,Matrix.one_mul]
  let Q : Full.space a η × M4 K := (⟨P,hP⟩,-Y)
  have zero : restrictMap J (added _ θ Q) = 0 := by
    change restrictMap J (P+fullSep θ (-Y)) = 0
    rw [map_neg,← sub_eq_add_neg,map_sub,h,restrict_sep,eq,sub_self]
  obtain ⟨s,t,e⟩ := G.split_ker p θ hp nz off mx Q zero
  change P + fullSep θ (-Y) = _ at e
  rw [map_neg,← sub_eq_add_neg] at e
  refine ⟨Y+vecMulVec f t,?_,?_⟩
  · rw [Matrix.mul_add,eq,mul_vecMulVec,G.hf,zero_vecMulVec,add_zero]
  have mem : fullSep η (vecMulVec f s) ∈ Full.space a η :=
    a.trace_separable_mem_physicalContractionSpan η _
  have id : fullSep θ (Y+vecMulVec f t) = P - fullSep η (vecMulVec f s) := by
    rw [map_add,sub_eq_iff_eq_add.mp e]
    abel
  rw [id]
  exact Submodule.sub_mem _ hP mem

end Six
end
end Length39.Small

#print axioms Length39.Small.Six.lifted_line


/-! Lifts for separate output lines agree by comparison with a third
line. This yields the whole six-dimensional family upstairs. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

omit [Fintype I] in
theorem fullSep_add (x y : V K) (C : M4 K) :
    fullSep (x+y) C = fullSep x C + fullSep y C := by
  apply LinearMap.ext
  intro T
  change matrixTracePairing C T • (x+y) = matrixTracePairing C T • x + matrixTracePairing C T • y
  rw [smul_add]

omit [Fintype I] in
theorem fullSep_smul (c : K) (x : V K) (C : M4 K) :
    fullSep (c • x) C = c • fullSep x C := by
  apply LinearMap.ext
  intro T
  change matrixTracePairing C T • (c • x) = c • matrixTracePairing C T • x
  rw [smul_comm]

omit [Fintype I] in
theorem separate_pair (x y : V K) (out : y ∉ Submodule.span K {η,x}) :
    ∃ z ∈ coordinateHyperplane η, z ⬝ᵥ x = 0 ∧ z ⬝ᵥ y ≠ 0 := by
  obtain ⟨z,zn,hz⟩ := separate_row _ y out
  refine ⟨z,hz _ (Submodule.subset_span (by simp)),?_,?_⟩
  · rw [dotProduct_comm]
    exact hz _ (Submodule.subset_span (by simp))
  rw [dotProduct_comm]
  exact zn

abbrev tensorSpace (a : Square K I) (η : V K) :=
  ⨅ θ : V K, (Full.space a η).comap (fullSep θ)

namespace Six
variable [IsAlgClosed K] {H : Submodule K (Chart K)} (G : Six a η J R f H)
include G

theorem clean_kernel (Q : Full.PhysMap K) (mem : Q ∈ Full.space a η)
    (zero : restrictMap J Q = 0) (r z : V K) (hz : z ∈ coordinateHyperplane η) :
    z ᵥ* Full.onRow r Q = 0 := by
  have land (l : P3 K) : moveWith Q r l ∈ restricted a η J :=
    G.mx.moves Q mem zero (vecMulVec l r)
  exact no_motion G.fr G.thin H G.dim (six_fills G.fr H G.dim G.into G.cap)
    G.into G.cap _ land (Full.onRow r Q) (fun l t => read_move t r Q l) z hz

theorem agree (x y : V K) (c : K) (cn : c ≠ 0)
    (X Y Z : M4 K) (hx : fullSep x X ∈ Full.space a η)
    (hy : fullSep y Y ∈ Full.space a η) (hz : fullSep (x+c • y) Z ∈ Full.space a η)
    (ex : J * X = J * Z) (ey : J * Y = J * Z)
    (xo : x ∉ Submodule.span K {η,y}) (yo : y ∉ Submodule.span K {η,x}) :
    X = Y := by
  let Q := fullSep x (X-Z) + c • fullSep y (Y-Z)
  have mem : Q ∈ Full.space a η := by
    have e : Q = fullSep x X + c • fullSep y Y - fullSep (x+c • y) Z := by
      rw [fullSep_add,fullSep_smul]
      unfold Q
      rw [map_sub,map_sub,smul_sub]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hx (Submodule.smul_mem _ _ hy)) hz
  have zero : restrictMap J Q = 0 := by
    unfold Q
    rw [map_add,map_smul,restrict_sep,restrict_sep,Matrix.mul_sub,Matrix.mul_sub,
      ex,ey,sub_self,map_zero,map_zero,smul_zero,add_zero]
  have eq (r z : V K) (h : z ∈ coordinateHyperplane η) :
      (z ⬝ᵥ x) • (r ᵥ* (X-Z)) + c • (z ⬝ᵥ y) • (r ᵥ* (Y-Z)) = 0 := by
    have hq := G.clean_kernel Q mem zero r z h
    unfold Q fullSep at hq
    rwa [map_add,map_smul,Full.sep_row,Full.sep_row,vecMul_add,vecMul_smul,vecMul_vecMulVec,
      vecMul_vecMulVec] at hq
  obtain ⟨u,hu,uy,ux⟩ := separate_pair y x xo
  obtain ⟨v,hv,vx,vy⟩ := separate_pair x y yo
  have xz (r : V K) : r ᵥ* (X-Z) = 0 := by
    have h := eq r u hu
    rw [uy,zero_smul,smul_zero,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left ux
  have yz (r : V K) : r ᵥ* (Y-Z) = 0 := by
    have h := eq r v hv
    rw [vx,zero_smul,zero_add] at h
    exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left cn)).resolve_left vy
  ext i j
  have hx' : X i j - Z i j = 0 := by simpa using congrFun (xz (Pi.single i 1)) j
  have hy' : Y i j - Z i j = 0 := by simpa using congrFun (yz (Pi.single i 1)) j
  exact (sub_eq_zero.mp hx').trans (sub_eq_zero.mp hy').symm

theorem lift_all (C : Chart K) (hc : C ∈ H) :
    ∃ X ∈ tensorSpace a η, J*X = C := by
  classical
  obtain ⟨p,hp,pn,off⟩ := G.outside_quiet
  obtain ⟨T,op,ne,max⟩ := G.joint
  let M := coordinateHyperplane p
  have proper : M ≠ ⊤ := by
    intro h
    have d : finrank K M + 1 = 4 := hyper_dim _ pn
    rw [h,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  let U := T ∩ {z | z ∉ M}
  have uop : OpenLine K U := op.inter (outside_open M)
  obtain ⟨x,hx,hxn⟩ := op.avoid ne (fun _ : Unit => M) (fun _ => proper)
  have xu : x ∈ U := ⟨hx,hxn ()⟩
  have good (z : V K) (hz : z ∈ U) : z ⬝ᵥ p ≠ 0 := by
    rw [dotProduct_comm]
    exact hz.2
  have lift (z : V K) (hz : z ∈ U) :
      ∃ X : M4 K, J*X = C ∧ fullSep z X ∈ Full.space a η :=
    G.lifted_line p z hp (good z hz) off (max z hz.1) C hc
  obtain ⟨X,eX,hX⟩ := lift x xu
  let L := Submodule.span K {η,x}
  have xn : x ∉ Submodule.span K {η} := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    apply good x xu
    rw [← hc,smul_dotProduct,show η ⬝ᵥ p = 0 from hp,smul_zero]
  have lt : L ≠ ⊤ := by
    have d : finrank K L ≤ 2 := by
      have le := finrank_span_le_card (R:=K) ({η,x} : Set (V K))
      rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at le
      have h := le.trans (Set.ncard_insert_le η {x})
      rw [Set.ncard_singleton] at h
      exact h
    intro top
    rw [top,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  let E := U ∩ {y | y ∉ L}
  have eop : OpenLine K E := uop.inter (outside_open L)
  obtain ⟨y,hy,yo⟩ := uop.avoid ⟨x,xu⟩ (fun _ : Unit => L) (fun _ => lt)
  have ey : y ∈ E := ⟨hy,yo ()⟩
  have mem (z : V K) (hz : z ∈ E) : fullSep z X ∈ Full.space a η := by
    obtain ⟨Y,eY,hY⟩ := lift z hz.1
    obtain ⟨c,cn,hc⟩ := uop.line x xu z
    obtain ⟨Z,eZ,hZ⟩ := lift _ hc
    have xo : x ∉ Submodule.span K {η,z} := by
      intro out
      obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp out
      by_cases tn : t = 0
      · rw [tn,zero_smul,add_zero] at h
        exact xn (Submodule.mem_span_singleton.mpr ⟨s,h⟩)
      apply hz.2
      apply (Submodule.smul_mem_iff _ tn).mp
      rw [show t • z = x - s • η from eq_sub_of_add_eq (by rw [add_comm];exact h)]
      exact L.sub_mem (Submodule.subset_span (by simp)) (L.smul_mem _ (Submodule.subset_span (by simp)))
    rw [G.agree x z c cn X Y Z hX hY hZ (eX.trans eZ.symm) (eY.trans eZ.symm) xo hz.2]
    exact hY
  refine ⟨X,(Submodule.mem_iInf _).mpr ?_,eX⟩
  intro z
  obtain ⟨t,tn,ht⟩ := eop.line y ey z
  have h := mem _ ht
  rw [fullSep_add,fullSep_smul] at h
  change fullSep z X ∈ Full.space a η
  exact (Submodule.smul_mem_iff _ tn).mp ((Submodule.add_mem_iff_right _ (mem _ ey)).mp h)

theorem impossible : False := by
  let Z := tensorSpace a η
  have sub : H ≤ Z.map (mulLeftLinearMap (Fin 4) K J) := fun C hc => G.lift_all C hc
  have low := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  rw [G.dim] at low
  let S := Full.space a η
  have mem (i : I) : contraction a η (1 : M4 K) i ∈ S := by
    have eq : contraction a η (1 : M4 K) i = Full.gen a η i := by
      apply LinearMap.ext
      intro T
      change a.toCoefficients.physicalContraction η i (T*1) = _
      rw [Matrix.mul_one]
    rw [eq]
    exact Full.member a η i
  have tiny := line_kernel_small a η 1 G.fr.hη G.fr.hreg 1 (Matrix.one_mul _) G.fr.hnz S mem
  rw [Fintype.card_fin] at tiny
  have dim : finrank K (M4 K) = 4*4 := by simp [M4,Module.finrank_matrix]
  have bound := strict_dimension 4 dim dim
    (matrixTracePairing (K := K) (P := Fin 4) (S := Fin 4))
    matrixTracePairing_injective Z S η G.fr.hη
    (a.trace_separable_mem_physicalContractionSpan η)
    (fun _ hc θ => (Submodule.mem_iInf _).mp hc θ) tiny
  have k := kernel_four G.fr G.hf G.fn G.mx G.thin H G.dim G.into G.cap
  have size := LinearMap.finrank_range_add_finrank_ker (K:=K)
    (V:=↥(Full.space a η)) (V₂:=Rank38.PhysMap K) (chartMap a η J)
  rw [chart_range] at size
  have cap := G.cap
  change 15*4 + 1 + 8 * finrank K Z ≤ 3 * finrank K (Full.space a η) at bound
  have endcap := (Nat.add_le_add cap k)
  have upper : finrank K (Full.space a η) ≤ 36 := size.symm.le.trans endcap
  have bad := ((Nat.add_le_add_left (Nat.mul_le_mul_left 8 low) (15*4+1)).trans bound).trans
    (Nat.mul_le_mul_left 3 upper)
  exact (by decide : ¬ (15*4+1 + 8*6 : ℕ) ≤ 3*36) bad

end Six
end
end Length39.Small

#print axioms Length39.Small.Six.impossible


/-! Restricting the full first conductor to a general chart cannot
have the minimum product size once the full test space has dimension
at least five. This follows from the supported-test bound on planes. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

abbrev firstActive (a : Square K I) (η : V K) := {i | active (Rank344.D a η) i}

theorem full_columns (p : Prepared a η) (hr : Fintype.card I = 39)
    (hi : 4 ≤ finrank K (Rank344.E a η)) :
    finrank K (Submodule.span K (a.U '' firstActive a η)) = 16 := by
  let G := firstActive a η
  let X := groupCore a G
  have top : X = ⊤ := by
    by_contra hn
    obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
    obtain ⟨u,un,off⟩ := separate_row X y hy
    have nz : u ≠ 0 := fun h => un (by rw [h,dotProduct_zero])
    have kill : Rank344.Phys a η ≤ (Full.rowEval u).ker := by
      intro C hc
      change u ᵥ* C = 0
      have col (x : V K) : C *ᵥ x ∈ X := by
        intro z
        rw [← mul_vecMulVec]
        apply a.mul_mem_span_of_gamma_supported
        intro i h
        have sub : Rank344.E a η ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
          apply Submodule.mul_le.mpr
          intro m _ d hd
          have hz : d i = 0 := by_contra fun e => h ⟨d,hd,e⟩
          change m i * d i = 0
          rw [hz,mul_zero]
        exact sub hc
      funext j
      have e := off _ (col (Pi.single j 1))
      rwa [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at e
    have cap := physical_row_cap p hr.le u nz
    have all : ((Full.rowEval u).domRestrict (Rank344.Phys a η)).ker = ⊤ :=
      top_unique fun x _ => kill x.property
    rw [all,finrank_top,Rank344.dim_phys] at cap
    omega
  have le := Submodule.finrank_mono
    (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) X le_rfl)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin,top,
    finrank_top,show finrank K (V K) = 4 by simp [V]] at le
  exact le_antisymm ((Submodule.finrank_le _).trans_eq (by simp [Module.finrank_matrix])) le

theorem rank_one_supported (G : Set I)
    (core : finrank K (groupCore a G) ≤ 1)
    (small : finrank K (a.toCoefficients.supportedTests G) ≤ 1) :
    ∃ L : Submodule K (V K), finrank K L ≤ 1 ∧
      ∀ C ∈ a.toCoefficients.supportedTests G, ∀ x : V K, x ᵥ* C ∈ L := by
  let T := a.toCoefficients.supportedTests G
  by_cases h : T = ⊥
  · refine ⟨⊥,by rw [finrank_bot];omega,?_⟩
    intro C hc x
    have e : C = 0 := h.le hc
    rw [e,vecMul_zero]
    exact Submodule.zero_mem _
  obtain ⟨C,hC,cn⟩ := T.ne_bot_iff.mp h
  have eq : Submodule.span K {C} = T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hC)
    (by rw [finrank_span_singleton cn];exact small)
  have sub : C.mulVecLin.range ≤ groupCore a G := by
    rintro _ ⟨x,rfl⟩ y
    rw [mulVecLin_apply,← Matrix.mul_vecMulVec]
    exact a.mul_mem_span_of_gamma_supported G _ ((Coefficients.mem_supportedTests _ _ _).mp hC) _
  have low : finrank K C.vecMulLinear.range ≤ 1 := by
    rw [← matrix_rank_eq_finrank_rowRange]
    exact (Submodule.finrank_mono sub).trans core
  refine ⟨C.vecMulLinear.range,low,?_⟩
  intro B hB x
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge hB)
  rw [vecMul_smul]
  exact Submodule.smul_mem _ _ ⟨x,rfl⟩

theorem first_ample [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (mx : Five39.Maximal a η)
    (high : 5 ≤ finrank K (Rank344.E a η)) :
    ample (fun i : firstActive a η => pts a η i.val) := by
  intro φ hφ
  obtain ⟨hm,mn⟩ := full_eval a η rd.core.hη φ hφ
  let m := φ ∘ pts a η
  obtain ⟨A,hA,he⟩ := hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η rd.core.hη ⟨A,hA⟩
  have mu : words a η u = m := by
    change a.toCoefficients.alpha (hyperplaneInput η u).val = _
    rw [show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    exact he
  have un : u ≠ 0 := fun h => mn (by change m = 0;rw [← mu,h,map_zero])
  let G := {i | active (Rank344.D a η) i ∧ m i ≠ 0}
  let p := fun i : firstActive a η => pts a η i.val
  let L := Submodule.span K (p '' {i | φ (p i) ≠ 0})
  have le : evaluated a η G ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨⟨i,hi.1⟩,hi.2,rfl⟩
  by_contra! low
  have dim : finrank K (evaluated a η G) ≤ 2 :=
    (Submodule.finrank_mono le).trans (Nat.le_of_lt_succ low)
  obtain ⟨Y,dy,row⟩ := rank_one_supported G (Four.group_small rd.nonzero hr mx dim)
    (Four.supported_one rect rd.nonzero hr mx dim)
  have mem (d : Rank344.D a η) :
      a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η u) ∈
        a.toCoefficients.supportedTests G := by
    rw [Coefficients.mem_supportedTests]
    intro i hi
    rw [a.gamma_conductorMatrix]
    change words a η u i * d.val i = 0
    rw [mu]
    by_cases h : m i = 0
    · rw [h,zero_mul]
    have off : d.val i = 0 := by_contra fun e => hi ⟨⟨_,d.property,e⟩,h⟩
    rw [off,mul_zero]
  have all : Rank344.Phys a η ≤ Y.comap (Full.rowEval u) := by
    rw [Rank344.Phys,a.conductorPhysicalSpace_eq_span_hyperplane η rd.core.hη]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨d,v⟩,rfl⟩
    change u ᵥ* a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η v) ∈ Y
    rw [a.conductorMatrix_hyperplane_reciprocity η rd.core.hη d v u]
    exact row _ (mem d) v
  let g := (Full.rowEval u).domRestrict (Rank344.Phys a η)
  have sub : g.range ≤ Y := by rintro _ ⟨x,rfl⟩; exact all x.property
  have s := (Submodule.finrank_mono sub).trans dy
  have k : finrank K g.ker ≤ 3 := physical_row_cap (as_prepared rd) hr.le u un
  have d := g.finrank_range_add_finrank_ker
  rw [Rank344.dim_phys] at d
  omega

theorem first_directions [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (high : 5 ≤ finrank K (Rank344.E a η)) :
    8 ≤ (evalLabel a η J '' firstActive a η).ncard := by
  classical
  let G := firstActive a η
  have span := full_columns (as_prepared rd) hr (by omega)
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have h := Submodule.finrank_mono (Submodule.span_le.mpr hs :
    Submodule.span K (a.U '' G) ≤ Submodule.span K (a.U '' B))
  change finrank K (Submodule.span K (a.U '' G)) = 16 at span
  rw [span,Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard] at h
  have le := count_independent a η J rect R f rd hr B hi
  have sub := Set.ncard_le_ncard (Set.image_mono (f := evalLabel a η J) hB)
  change _ ≤ (evalLabel a η J '' G).ncard
  omega

theorem first_projected [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (mx : Five39.Maximal a η)
    (safe : safeAmple (pts a η) J) (high : 5 ≤ finrank K (Rank344.E a η))
    (d : 2 ≤ finrank K (Rank344.D a η)) :
    finrank K (Rank344.D a η) + 3 ≤ finrank K (M3 a η J * Rank344.D a η) := by
  have fr := rd.core
  have nz' := projected_nozero a η J rect rd.nonzero fr.hη fr.hgen (rows_inj _ _ fr.hR)
    fr.hg fr.h1 hr.le
  have nz : ∀ m ∈ M3 a η J, ∀ w ∈ Rank344.D a η, m*w = 0 → m = 0 ∨ w = 0 :=
    fun _ hm _ hw => nz' _ hm _ (full_word_restricted a η J hw)
  have inj := word_injective a η J fr.hη (rows_inj J R fr.hR)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj inj]
    simp [P3]
  by_contra! small
  have hlow := coordinate_product_growth_of_noZeroDivisors _ _
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (M3 a η J)))
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (Rank344.D a η))) nz
  have eq : finrank K (M3 a η J * Rank344.D a η) = finrank K (Rank344.D a η) + 2 := by omega
  let G := firstActive a η
  obtain ⟨A,hA,ha,off⟩ := safe G (first_ample rect rd hr mx high)
  have labels := first_directions rect rd hr high
  have cap := (first_cap rect rd hr).1
  have enough : finrank K (Rank344.D a η) + 4 ≤ (evalLabel a η J '' G).ncard :=
    (by omega : finrank K (Rank344.D a η) + 4 ≤ 8).trans labels
  obtain ⟨N,le,two,four,live⟩ := shorten _ hm fr.h1 (evalLabel a η J)
    (fun i j h => funext fun m => h _ m.property) A ha (Rank344.D a η)
    d nz eq (fun _ h => hA h) enough
  have val (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ (J *ᵥ pts a η i) := by
    rw [value,← dotProduct_mulVec]
  exact conic_contradiction _ _ off _ inj val _ two four live
    (fun m hm d hd => nz m hm d (le hd))

end
end Length39.Small

#print axioms Length39.Small.first_projected



/-! Simultaneous chart selection and the short list of surviving
first-conductor profiles for second dimension at most two. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Five39 Three
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {S : Set (V K)} {n : ℕ}

structure Refined (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (f : V K) (n : ℕ) : Prop extends Selected a η J R f n where
  joint : JointOpen (Full.space a η) J
  max : Five39.Maximal a η

theorem choose_refined [Infinite K] (A : Data a η S n) (dense : DenseGood a η S n) :
    ∃ f ∈ S, ∃ c J R, Refined (a.rescale c) η J R f n := by
  obtain ⟨T,op,ne,mx⟩ := maximal_charts a η
  obtain ⟨U,u,nu,max⟩ := choose_joint (Full.space a η)
  obtain ⟨f,⟨hs,ht,hu⟩,c,J,R,G,loss⟩ := dense (T ∩ U) (op.inter u) (meet_open T U op u ne nu)
  refine ⟨f,hs,c,J,R,⟨G,A.thin,(mx f ht J R G.ker G.rd.core.hR).rescale c,
    (A.win.center f hs).1,loss⟩,?_,Five39.max_rescale a η A.max c⟩
  rw [space_rescale]
  exact max f hu J R G.ker G.rd.core.hR

namespace Refined
variable [CharZero K] [IsAlgClosed K] (G : Refined a η J R f n)
include G

omit [CharZero K] in
theorem no_six (low : finrank K (M3 a η J * B0 a η) ≤ 20) :
    finrank K (projected a η J) ≤ 5 := by
  by_contra! big
  have row := G.toGood.row_bound
  have cap := chart_upper a η J G.rd.core.hη
  have dh : finrank K (projected a η J) = 6 := by omega
  have six : Six a η J R f (projected a η J) :=
    ⟨G.rd.core,G.rd.hf,G.fn,G.mx,G.joint,G.thin,dh,all_directions _ _ _ G.rd.core.hη,by omega⟩
  exact six.impossible

omit [CharZero K] in
theorem star_projection (rect : RectBound K 3 33) (hi : 2 ≤ finrank K (Rank344.D a η)) :
    finrank K (Rank344.D a η) + 3 ≤ finrank K (projected a η J) := by
  obtain ⟨cap,four,three,two⟩ := first_cap rect G.rd G.size
  have large : 5 ≤ finrank K (Rank344.E a η) := by omega
  have growth := first_projected rect G.rd G.size G.max G.safe large hi
  let L := M3 a η J * Rank344.D a η
  let P := L.comap a.toCoefficients.gamma
  have le : L ≤ Rank344.E a η :=
    Submodule.mul_le.mpr fun _ hm _ hw => Submodule.mul_mem_mul (M_sub a η J hm) hw
  have inc : L ≤ E3 a η J :=
    Submodule.mul_le.mpr fun _ hm _ hw => Submodule.mul_mem_mul hm (full_word_restricted a η J hw)
  have sub : P ≤ Rank344.Phys a η := fun _ hx => le hx
  have sub' : P ≤ physical a η J := fun _ hx => inc hx
  have eq : P.map a.toCoefficients.gamma = L := by
    rw [show P = L.comap a.toCoefficients.gamma from rfl,Submodule.map_comap_eq]
    exact inf_eq_right.mpr (le.trans (mul_conductor_le _ _))
  have low := Submodule.finrank_map_le a.toCoefficients.gamma P
  rw [eq] at low
  let T := mulLeftLinearMap (Fin 4) K J
  have inj : Function.Injective (T.domRestrict P) := by
    intro x y e
    have h : (⟨x.val,sub x.property⟩ : Rank344.Phys a η) = ⟨y.val,sub y.property⟩ := G.toGood.star_injective large e
    exact Subtype.ext (congrArg (fun C : Rank344.Phys a η => C.val) h)
  have top := Submodule.finrank_mono (Submodule.map_mono (f:=T) sub')
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj] at top
  exact growth.trans (low.trans top)

theorem five (rect : RectBound K 3 33) (hn : n ≤ 2) (hd : 5 ≤ finrank K (D3 a η J)) :
    finrank K (D3 a η J) = 5 ∧ finrank K (M3 a η J * B0 a η) = 21 ∧
    finrank K (projected a η J) = 6 ∧ finrank K (Rank344.D a η) = 3 ∧
    finrank K (Rank344.E a η) = 6 := by
  obtain ⟨d,p⟩ := G.toSelected.five_profile rect hn hd
  have low := G.no_six
  have big := G.star_projection rect
  omega

theorem one (rect : RectBound K 3 33) (hn : n = 1) :
    finrank K (D3 a η J) = 5 ∧ finrank K (M3 a η J * B0 a η) = 21 ∧
    finrank K (projected a η J) = 6 ∧ finrank K (Rank344.D a η) = 3 ∧
    finrank K (Rank344.E a η) = 6 := by
  have dz := (projected_budget G.rd.core G.size).1
  rw [G.dim] at dz
  exact G.five rect (by omega) (by omega)

theorem four (rect : RectBound K 3 33) (hn : n ≤ 2) (hd : finrank K (D3 a η J) = 4) :
    n = 2 ∧ 5 ≤ finrank K (projected a η J) ∧
      (finrank K (Rank344.D a η) ≤ 2 →
        finrank K (M3 a η J * B0 a η) ≤ 21 ∧
        (finrank K (M3 a η J * B0 a η) ≤ 20 → finrank K (projected a η J) = 5)) ∧
      (finrank K (Rank344.D a η) = 3 →
        21 ≤ finrank K (M3 a η J * B0 a η) ∧ finrank K (M3 a η J * B0 a η) ≤ 22 ∧
        finrank K (projected a η J) = 6 ∧ finrank K (Rank344.E a η) = 6) ∧
      (finrank K (Rank344.D a η) = 4 →
        finrank K (M3 a η J * B0 a η) = 23 ∧ finrank K (projected a η J) = 7 ∧
        finrank K (Rank344.E a η) = 7) := by
  obtain ⟨h,profile⟩ := G.toSelected.four_profile rect hn hd
  obtain ⟨_,four,three,_⟩ := first_cap rect G.rd G.size
  have extra := extra_product G.rd.core G.size
  have big := G.star_projection rect
  have lower := G.toGood.row_bound
  have full := G.toGood.star_bound
  have small := G.no_six
  omega

end Refined
end
end Length39.Small

#print axioms Length39.Small.Refined.one
#print axioms Length39.Small.Refined.four


/-! Two projected directions support no nonzero word from the output
code. Equality in the four-dimensional span would put both classes on
one column line. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem two_points [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (G : Set I) (few : (evalLabel a η J '' G).ncard ≤ 2)
    (x : I → K) (hx : x ∈ a.toCoefficients.gamma.range)
    (off : ∀ i ∉ G, x i = 0) : x = 0 := by
  classical
  obtain ⟨C,rfl⟩ := hx
  by_contra h
  have cn : C ≠ 0 := fun e => h (by rw [e,map_zero])
  have ex : ∃ y : V K, C *ᵥ y ≠ 0 := by
    by_contra! no
    exact cn (Full.matrix_ext (fun y => (no y).trans (zero_mulVec _).symm))
  obtain ⟨y,yn⟩ := ex
  let L := Submodule.span K {C *ᵥ y}
  have dl : finrank K L = 1 := finrank_span_singleton yn
  have into : L ≤ groupCore a G := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    intro v
    rw [← Matrix.mul_vecMulVec]
    exact a.mul_mem_span_of_gamma_supported G C off _
  let T := Submodule.span K (a.U '' G)
  have sub := matricesColumns_le_of_le_core T L into
  have low := Submodule.finrank_mono sub
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,dl,Fintype.card_fin] at low
  have high : finrank K T ≤ 4 := by
    obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty K a.U) (Set.empty_subset G)
    have le : T ≤ Submodule.span K (a.U '' B) := Submodule.span_le.mpr hs
    have bound := Submodule.finrank_mono le
    have eb : finrank K (Submodule.span K (a.U '' B)) = B.ncard := by
      rw [Set.image_eq_range,finrank_span_eq_card
        (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard]
    have size := count_independent a η J rect R f rd hr B hi
    have short := (Set.ncard_le_ncard (Set.image_mono (f := evalLabel a η J) hB)).trans few
    omega
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,dl,Fintype.card_fin]
    exact high)
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    intro i hi
    have m := eq.ge (show a.U i ∈ T from Submodule.subset_span ⟨i,hi,rfl⟩)
    obtain ⟨A,hA,e⟩ := m
    change A.transpose = a.U i at e
    rw [← e,transpose_transpose]
    exact hA
  have cap := Length39.line_two a rect rd.nonzero hr.le G L dl cols
  have small : finrank K T ≤ 2 := (a.finrank_span_coefficients_le_ncard G).trans cap
  omega

end
end Length39.Small

#print axioms Length39.Small.two_points


/-! A subspace meeting no sums of two eigenlines has growth at least
two unless some multiplier annihilates the entire subspace. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M X : Submodule K (I → K)}

def NoPairPoints (M X : Submodule K (I → K)) : Prop :=
  ∀ y z, IsPointWord M y → IsPointWord M z → ∀ a b : K,
    a • y + b • z ∈ X → a • y + b • z = 0

theorem invariant_not_near (one : (1 : I → K) ∈ M) (no : NoPairPoints M X)
    (live : X ≠ ⊥) (E : Submodule K (I → K)) (sub : X ≤ E)
    (near : finrank K E ≤ finrank K X + 1) (inv : M * E ≤ E) : False := by
  have eq : M * E = E := le_antisymm inv (le_mul_of_one_mem _ _ one)
  have notzero : ¬E ≤ ⊥ := fun h => live (le_bot_iff.mp (sub.trans h))
  have ex : ∃ y ∈ E, IsPointWord M y := by
    by_contra! h
    exact notzero (invariant_le_of_pointWords _ _ _ one eq (fun y hy py => False.elim (h y hy py)))
  obtain ⟨y,hy,py⟩ := ex
  have out : y ∉ X := by
    intro h
    have z := no y y py py 1 0 (by simpa using h)
    exact py.1 (by simpa using z)
  have join : X ⊔ Submodule.span K {y} = E := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    rw [Submodule.finrank_sup_span_singleton out]
    exact near
  have top : E ≤ Submodule.span K {y} := by
    apply invariant_le_of_pointWords _ _ _ one eq
    intro z hz pz
    obtain ⟨x,hx,w,hw,h⟩ := Submodule.mem_sup.mp (join.ge hz)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have val : (1:K) • z + (-c) • y = x := by
      rw [one_smul,neg_smul,← h]
      abel
    have x0 : x = 0 := val.symm.trans (no z y pz py 1 (-c) (val.symm ▸ hx))
    exact Submodule.mem_span_singleton.mpr ⟨c,by rwa [x0,zero_add] at h⟩
  obtain ⟨x,hx,xn⟩ := X.ne_bot_iff.mp live
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (top (sub hx))
  have cn : c ≠ 0 := fun h => xn (by rw [← hc,h,zero_smul])
  exact out ((Submodule.smul_mem_iff _ cn).mp (hc.symm ▸ hx))

theorem pair_growth (one : (1 : I → K) ∈ M) (dim : finrank K M = 3)
    (no : NoPairPoints M X) (live : ∀ m ∈ M, m ≠ 0 → ∃ x ∈ X, m*x ≠ 0) :
    finrank K X + 2 ≤ finrank K (M*X) := by
  classical
  let E := M*X
  let D := conductor E M
  have mn : M ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨m,hm,n⟩ := M.ne_bot_iff.mp mn
  obtain ⟨x,hx,xm⟩ := live m hm n
  have xn : x ≠ 0 := fun h => xm (by rw [h,mul_zero])
  have non : X ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,hx,xn⟩
  have sub : X ≤ D := (mul_le_iff_le_conductor _ _ _).mp le_rfl
  have de : D ≤ E := conductor_le_of_one_mem _ _ one
  have xe : X ≤ E := sub.trans de
  by_contra! small
  change finrank K E < _ at small
  have eq : X = D := by
    by_contra h
    have lo := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub h)
    have same := Submodule.eq_of_le_of_finrank_le de (by omega)
    have inv : M*E ≤ E := by
      conv_lhs => rw [← same]
      exact mul_conductor_le M E
    exact invariant_not_near one no non E xe (by omega) inv
  have saturated : M * conductor E M = E := by rw [← show X = conductor E M from eq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp xn
  let G := coordinateComponent E i
  have bound := saturated_component_restriction_finrank_le M E one i
  rw [saturated,← show X = conductor E M from eq] at bound
  have drop : (coordinateRestriction M G).ker ≠ ⊥ := by
    intro hz
    have sz := (coordinateRestriction M G).finrank_range_add_finrank_ker
    rw [hz,finrank_bot] at sz
    change finrank K (coordinateRestriction M G).range ≤ _ at bound
    omega
  obtain ⟨v,hv,vn⟩ := Submodule.ne_bot_iff _ |>.mp drop
  obtain ⟨y,hy,yn⟩ := live v.val v.property (fun e => vn (Subtype.ext e))
  have es : ∀ t ∈ E, coordinateProjection K G t ∈ E := coordinateComponent_stable E i
  have ds : ∀ t ∈ X, coordinateProjection K G t ∈ X := by
    rw [show X = conductor E M from eq]
    apply (saturated_coordinateProjection_stable_iff M E G).mpr
    rw [saturated]
    exact es
  have liveG : coordinateSection K X G ≠ ⊥ := by
    rw [← coordinateProjection_map_eq_section _ _ ds]
    refine (Submodule.ne_bot_iff _).mpr ⟨_,⟨x,hx,rfl⟩,?_⟩
    intro h
    have hv := congrFun h i
    rw [coordinateProjection_apply,Set.indicator_of_mem (mem_coordinateComponent_self E i)] at hv
    exact hi hv
  have other : coordinateSection K X Gᶜ ≠ ⊥ := by
    rw [← coordinateProjection_map_eq_section _ _ (coordinateProjection_compl_stable X G ds)]
    refine (Submodule.ne_bot_iff _).mpr ⟨_,⟨y,hy,rfl⟩,?_⟩
    intro h
    apply yn
    funext j
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases hj : j ∈ G
    · rw [show v.val j = 0 from congrFun (LinearMap.mem_ker.mp hv) ⟨j,hj⟩,zero_mul]
    have z : y j = 0 := by simpa [hj] using congrFun h j
    rw [z,mul_zero]
  have step (L : Set I) (pos : coordinateSection K X L ≠ ⊥) :
      finrank K (coordinateSection K X L) < finrank K (coordinateSection K E L) := by
    let V := coordinateSection K X L
    have inc : V ≤ coordinateSection K E L := inf_le_inf_right _ xe
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_not_ge inc
    intro back
    have inv : M*V ≤ V := by
      apply le_trans _ back
      apply Submodule.mul_le.mpr
      intro m hm d hd
      obtain ⟨dx,dz⟩ := mem_coordinateSection.mp hd
      exact mem_coordinateSection.mpr ⟨Submodule.mul_mem_mul hm dx,
        fun i ih => by rw [Pi.mul_apply,dz i ih,mul_zero]⟩
    have noV : NoPairPoints M V := fun y z hy hz a b h => no y z hy hz a b h.1
    exact invariant_not_near one noV pos V le_rfl (by omega) inv
  have hg := step G liveG
  have hc := step Gᶜ other
  have xsplit := finrank_coordinateSection_add_compl X G ds
  have esplit := finrank_coordinateSection_add_compl E G es
  omega

end
end Length39.Small

#print axioms Length39.Small.pair_growth


/-! At minimum full growth, the full first multiplication has no
zero divisors. A bad multiplier would have a kernel of dimension one
on the conductor but at least three on its product. The resulting
small growth contradicts the two-direction test bound. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem no_point_pair (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (X : Submodule K (I → K)) (inc : X ≤ a.toCoefficients.gamma.range) :
    NoPairPoints (M3 a η J) X := by
  intro x y px py s t h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp px.1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp py.1
  let L := evalLabel a η J
  let B := ({L i,L j} : Set _)
  let G := L ⁻¹' B
  have cap : (L '' G).ncard ≤ 2 := by
    have sub : L '' G ⊆ B := Set.image_preimage_subset _ _
    have b := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le (L i) {L j})
    rwa [Set.ncard_singleton] at b
  apply two_points rect rd hr G cap _ (inc h)
  intro k hk
  have x0 : x k = 0 := by
    by_contra n
    apply hk
    change L k ∈ B
    apply Set.mem_insert_iff.mpr
    exact Or.inl (funext fun m => (isPointWord_iff_constant_on_support _ _).mp px |>.2
      m.val m.property k i n hi)
  have y0 : y k = 0 := by
    by_contra n
    apply hk
    change L k ∈ B
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (funext fun m =>
      (isPointWord_iff_constant_on_support _ _).mp py |>.2 m.val m.property k j n hj)))
  simp [x0,y0]

theorem projected_action (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) :
    ∀ m ∈ M3 a η J, ∀ x ∈ Rank344.D a η, m*x = 0 → m = 0 ∨ x = 0 :=
  fun _ hm _ hd => projected_nozero a η J rect rd.nonzero rd.core.hη rd.core.hgen
    (rows_inj _ _ rd.core.hR) rd.core.hg rd.core.h1 hr.le _ hm _ (full_word_restricted a η J hd)

theorem collision_cap (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (u : V K) (un : u ≠ 0) :
    finrank K ((LinearMap.mulLeft K (words a η u)).domRestrict (Rank344.D a η)).ker ≤ 1 := by
  let D := Rank344.D a η
  let F := (LinearMap.mulLeft K (words a η u)).domRestrict D
  let Y := F.ker.map D.subtype
  let T := (Full.rowEval u).domRestrict (Rank344.Phys a η)
  let B := T.ker.map (Rank344.Phys a η).subtype
  have sub : M3 a η J * Y ≤ B.map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨v,rfl⟩ _ ⟨d,hd,rfl⟩
    let C := a.conductorMatrix (coordinateHyperplane η) d
    let X := C (hyperplaneInput η (v ᵥ* J))
    have read : a.toCoefficients.gamma X = word a η J v * d.val :=
      a.gamma_conductorMatrix _ d _
    have mem : X ∈ Rank344.Phys a η := by
      change a.toCoefficients.gamma X ∈ Rank344.E a η
      rw [read]
      exact Submodule.mul_mem_mul (M_sub _ _ J ⟨v,rfl⟩) d.property
    have zero : C (hyperplaneInput η u) = 0 := by
      apply a.gamma_injective
      rw [map_zero]
      exact (a.gamma_conductorMatrix _ d _).trans (LinearMap.mem_ker.mp hd)
    refine ⟨X,⟨⟨X,mem⟩,?_,rfl⟩,read⟩
    change u ᵥ* X = 0
    exact (a.conductorMatrix_hyperplane_reciprocity η rd.core.hη d _ _).trans
      (by rw [show a.conductorMatrix _ d (hyperplaneInput η u) = 0 from zero,vecMul_zero])
  have hi := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  have cap : finrank K T.ker ≤ 3 := physical_row_cap (as_prepared rd) hr.le u un
  have bdim : finrank K B = finrank K T.ker := Submodule.finrank_map_subtype_eq _ _
  have yd : finrank K Y = finrank K F.ker := Submodule.finrank_map_subtype_eq _ _
  change finrank K F.ker ≤ 1
  by_cases yn : Y = ⊥
  · rw [yn,finrank_bot] at yd
    omega
  have dM : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ rd.core.hη
      (rows_inj _ _ rd.core.hR))]
    simp [P3]
  have into : Y ≤ D := by rintro _ ⟨d,_,rfl⟩; exact d.property
  have lo := coordinate_product_growth_of_noZeroDivisors (M3 a η J) Y
    (Submodule.one_le_finrank_iff.mp (by omega)) yn
    (fun m hm x hx => projected_action rect rd hr _ hm _ (into hx))
  omega

theorem first_injective (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (mx : Five39.Maximal a η)
    (large : 5 ≤ finrank K (Rank344.E a η))
    (tight : finrank K (Rank344.E a η) = finrank K (Rank344.D a η) + 3) :
    ∀ m ∈ Rank344.M a η, ∀ x ∈ Rank344.D a η, m*x = 0 → m = 0 ∨ x = 0 := by
  rintro _ ⟨A,hA,rfl⟩ x hx off
  by_cases zero : a.toCoefficients.alpha A = 0
  · exact Or.inl zero
  right
  by_contra xn
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η rd.core.hη ⟨A,hA⟩
  let m := words a η u
  have eq : m = a.toCoefficients.alpha A := by
    change a.toCoefficients.alpha (hyperplaneInput η u).val = _
    rw [show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
  have un : u ≠ 0 := fun e => zero (eq.symm.trans (by unfold m;rw [e,map_zero]))
  have kill : m*x = 0 := by rw [eq,off]
  let D := Rank344.D a η
  let E := Rank344.E a η
  let F := (LinearMap.mulLeft K m).domRestrict D
  let T := (LinearMap.mulLeft K m).domRestrict E
  let X := F.range
  have inc : X ≤ a.toCoefficients.gamma.range := by
    rintro _ ⟨d,rfl⟩
    exact mem_conductor.mp d.property _ (words_mem _ _ _)
  have live : ∀ n ∈ M3 a η J, n ≠ 0 → ∃ w ∈ X, n*w ≠ 0 := by
    rintro n hn nn
    by_contra! bad
    let φ := dotProductBilin K K u
    have pn : φ ≠ 0 := by
      obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ un
      intro h
      have e : u ⬝ᵥ t = 0 := DFunLike.congr_fun h t
      rw [dotProduct_comm,ht] at e
      exact one_ne_zero e
    let p := fun i : firstActive a η => pts a η i.val
    let G := {i | n i = 0}
    have low := first_ample rect rd hr mx large φ pn
    have sub : Submodule.span K (p '' {i | φ (p i) ≠ 0}) ≤ evaluated a η G := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨d,hd,dn⟩ := i.property
      have nz : m i.val ≠ 0 := by unfold m; rw [words_apply]; exact hi
      have zz : n i.val * (m i.val * d i.val) = 0 :=
        congrFun (bad _ (show F ⟨d,hd⟩ ∈ X from ⟨⟨d,hd⟩,rfl⟩)) i.val
      exact Submodule.subset_span ⟨i.val,(mul_eq_zero.mp zz).resolve_right (mul_ne_zero nz dn),rfl⟩
    obtain ⟨v,hv⟩ := hn
    have vn : v ≠ 0 := fun e => nn (by rw [← hv,e,map_zero])
    have high := (small_span a η J (rows_inj _ _ rd.core.hR) rd.core.hg G v vn
      (fun i hi => by rw [hv];exact hi)).2
    exact (by decide : ¬(3:ℕ) ≤ 2) (low.trans ((Submodule.finrank_mono sub).trans high))
  have lower := pair_growth rd.core.h1
    (show finrank K (M3 a η J) = 3 by
      rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ rd.core.hη
        (rows_inj _ _ rd.core.hR))]
      simp [P3]) (no_point_pair rect rd hr X inc) live
  have sub : M3 a η J * X ≤ T.range := by
    apply Submodule.mul_le.mpr
    rintro n hn _ ⟨d,rfl⟩
    exact ⟨⟨_,Submodule.mul_mem_mul (M_sub _ _ _ hn) d.property⟩,mul_left_comm m n d.val⟩
  have high := Submodule.finrank_mono sub
  let g := (LinearMap.mulRight K x).domRestrict (M3 a η J)
  have gi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro n e
    exact Subtype.ext ((projected_action rect rd hr _ n.property _ hx e).resolve_right xn)
  have ss : g.range ≤ T.ker.map E.subtype := by
    rintro _ ⟨n,rfl⟩
    refine ⟨⟨_,Submodule.mul_mem_mul (M_sub _ _ _ n.property) hx⟩,?_,rfl⟩
    change m * (n.val * x) = 0
    rw [mul_left_comm,kill,mul_zero]
  have k := Submodule.finrank_mono ss
  rw [LinearMap.finrank_range_of_inj gi,Submodule.finrank_map_subtype_eq] at k
  have dm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ rd.core.hη
      (rows_inj _ _ rd.core.hR))]
    simp [P3]
  have small : finrank K F.ker ≤ 1 := collision_cap rect rd hr u un
  have fd : finrank K X + finrank K F.ker = finrank K D := F.finrank_range_add_finrank_ker
  have td : finrank K T.range + finrank K T.ker = finrank K E := T.finrank_range_add_finrank_ker
  change finrank K E = finrank K D + 3 at tight
  omega

end
end Length39.Small

#print axioms Length39.Small.first_injective


/-! The high first-conductor profile is independent of the projected
second dimension once the symmetric families have no plane kernel. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {n : ℕ}

theorem Good.high_fixed_row_space [CharZero K] [IsAlgClosed K]
    (G : Good a η J R f n) (rect : RectBound K 3 33) (loss : no_plane a η J)
    (hd : 4 ≤ finrank K (D3 a η J)) (low : finrank K (M3 a η J * B0 a η) ≤ 20)
    (gap : finrank K (projected a η J) ≤ finrank K (D3 a η J))
    (dmax : finrank K (D3 a η J) ≤ 5) :
    ∃ S : Submodule K (V K), finrank K S + 2 = finrank K (projected a η J) ∧
      ∀ C ∈ projected a η J, ∀ v, v ᵥ* C ∈ S := by
  have fr := G.rd.core
  have db := (projected_growth rect G.rd G.size (by omega)).2
  let p := finrank K (projected a η J) - 2
  have dim (u : P3 K) (un : u ≠ 0) : finrank K (chartEval a η J u).range = p := by
    have upper := chart_upper a η J fr.hη
    have bound := Rank38.row_cap a η J R fr u un
    have high : 2 ≤ finrank K (evalH a η J u).ker := by
      by_contra! small
      exact gap.not_gt (rank_gap a η J fr.hη loss fr.h1 (by omega) _ un (by omega))
    have h := (evalH a η J u).finrank_range_add_finrank_ker
    change finrank K (evalH a η J u).range = _
    have s : finrank K (evalH a η J u).ker = 2 := by omega
    rw [s] at h
    exact (Nat.eq_sub_of_add_eq h)
  have sym (d : D3 a η J) (u v : P3 K) : pencil a η J d u v = pencil a η J d v u :=
    pencil_sym a η J fr.hη _ ⟨d,rfl⟩ u v
  have inj : Function.Injective (pencil a η J) := by
    intro x y e
    apply sub_eq_zero.mp
    let d := x-y
    have he : pencil a η J d = 0 := by unfold d; rw [map_sub,e,sub_self]
    change d = 0
    by_contra ne
    have h : Y a η J d = 0 := by
      apply LinearMap.ext
      intro u
      apply Subtype.ext
      apply rowLinearEquiv.injective
      rw [LinearMap.zero_apply,Submodule.coe_zero,map_zero]
      exact DFunLike.congr_fun he u
    have lo := loss d ne
    rw [h,LinearMap.range_zero,finrank_bot] at lo
    omega
  have free (d : D3 a η J) (kill : ∀ u v, pencil a η J d u v = 0) : d = 0 := by
    apply inj
    rw [map_zero]
    exact LinearMap.ext fun u => LinearMap.ext (kill u)
  have d : 4 ≤ finrank K (D3 a η J) := by omega
  obtain ⟨S,ds,le⟩ := fixed_rows (chartEval a η J) (pencil a η J) (Y a η J) sym
    (fun d u v => by
      change v ᵥ* (J * first a η J d u) = rowLinearEquiv (J * first a η J d u) v
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]) p (by unfold p; omega) dim d free (pencil_spans a η J) (by unfold p; omega)
  obtain ⟨u,un⟩ := exists_ne (0 : P3 K)
  have size := (dim u un).ge.trans (Submodule.finrank_mono (le u))
  refine ⟨S,?_,fun C hc v => le v ⟨⟨C,hc⟩,rfl⟩⟩
  unfold p at size ds
  omega


variable [CharZero K] [IsAlgClosed K]
namespace Selected
variable (G : Selected a η J R f n)
include G

theorem high_strict_gap (rect : RectBound K 3 33) (hd4 : 4 ≤ finrank K (D3 a η J))
    (low : finrank K (M3 a η J * B0 a η) ≤ 20) :
    finrank K (D3 a η J) < finrank K (projected a η J) := by
  by_contra! small
  have db := (projected_growth rect G.rd G.size (by omega)).2
  have dmax := G.toGood.at_most_five rect G.mx G.thin G.fn G.loss
  obtain ⟨S,ds,rows⟩ := G.toGood.high_fixed_row_space rect G.loss hd4 low small dmax
  have growth := fixed_growth rect G.rd G.size G.safe S (by omega) (by omega)
  have cap := product_space a η J R G.rd.core S rows
  omega

theorem high_five_profile (rect : RectBound K 3 33) (hd4 : 4 ≤ finrank K (D3 a η J))
    (hd : 5 ≤ finrank K (D3 a η J)) :
    finrank K (D3 a η J) = 5 ∧
      ((finrank K (M3 a η J * B0 a η) = 20 ∧ finrank K (projected a η J) = 6 ∧
        finrank K (Rank344.D a η) = 2 ∧ finrank K (Rank344.E a η) = 5) ∨
       (finrank K (M3 a η J * B0 a η) = 21 ∧ finrank K (projected a η J) ≤ 6 ∧
        finrank K (Rank344.D a η) = 3 ∧ finrank K (Rank344.E a η) = 6)) := by
  have cost := G.toGood.five_cost G.loss hd
  obtain ⟨cap,d,e,b⟩ := G.toGood.at_five rect hd
  have step := G.toGood.at_most_five rect G.mx G.thin G.fn G.loss
  have extra := extra_product G.rd.core G.size
  obtain ⟨_,_,three,two⟩ := first_cap rect G.rd G.size
  have gap := G.high_strict_gap rect hd4
  have big := G.toGood.full_six G.mx G.thin G.fn
  omega

end Selected

theorem Refined.high_five (G : Refined a η J R f n) (rect : RectBound K 3 33)
    (hd : 5 ≤ finrank K (D3 a η J)) :
    finrank K (D3 a η J) = 5 ∧ finrank K (M3 a η J * B0 a η) = 21 ∧
    finrank K (projected a η J) = 6 ∧ finrank K (Rank344.D a η) = 3 ∧
    finrank K (Rank344.E a η) = 6 := by
  obtain ⟨d,p⟩ := G.toSelected.high_five_profile rect (by omega) hd
  have low := G.no_six
  have big := G.star_projection rect
  omega

end
end Length39.Small

#print axioms Length39.Small.Refined.high_five


