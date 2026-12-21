module

public import RegularSupport40

@[expose] public section

/-! The full first word supplies a cyclic vector and an invariant-plane argument. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


structure CyclicAction (a : Square K I) (η r : V K) extends FullAction a η r where
  w : I → K
  τ : V K ≃ₗ[K] V K
  base : ∀ x, ∃ C : M4 K, words a η x * w = a.toCoefficients.gamma C ∧
    ∀ t : V K, t ᵥ* C = P t (τ x)
  exchange : ∀ x y, P x (τ y) = P y (τ x)

theorem RegularCase.cyclic [IsAlgClosed K] (A : RegularCase a η S)
    (rect : RectBound K 3 33) (T : FullAction a η r) :
    ∃ C : CyclicAction a η r, C.toFullAction = T := by
  obtain ⟨w,hw,wn⟩ := (Rank344.D a η).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp A.saturated.1.ge)
  let d : Rank344.D a η := ⟨w,hw⟩
  let C := Cubic.matrix a η d
  have move (x t : V K) : t ᵥ* C x = T.P x (t ᵥ* C r) := by
    apply T.inj
    rw [T.act]
    apply LinearMap.ext
    intro z
    have eq : C x * realize a η z r = C r * realize a η z x := by
      rw [← first_beta (a:=a),← first_beta (a:=a)]
      unfold C
      rw [Cubic.evaluate,Cubic.evaluate,beta_realize,beta_realize,mul_mul_mul_comm,
        mul_mul_mul_comm (words a η r),mul_comm (words a η x)]
    change (t ᵥ* C x) ᵥ* realize a η z r = (t ᵥ* C r) ᵥ* realize a η z x
    rw [vecMul_vecMul,eq,vecMul_vecMul]
  let L := (C r).vecMulLinear
  have row (x t : V K) : t ᵥ* C x = T.P t (L x) := by
    rw [show t ᵥ* C x = x ᵥ* C t from Cubic.symmetric _ _ A.data.win.prep.hη d t x]
    exact move _ _
  have inj : Function.Injective L := by
    intro x y e
    apply full_injection rect A.data.win.prep A.data.size d
      (fun z => wn (congrArg Subtype.val z))
    apply rowLinearEquiv.injective
    apply LinearMap.ext
    intro t
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply]
    exact (row x t).trans ((congrArg (T.P t) e).trans (row y t).symm)
  refine ⟨⟨T,w,LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,
    fun x => ⟨C x,(Cubic.evaluate _ _ d x).symm,row x⟩,?_⟩,rfl⟩
  intro x y
  exact (move x y).symm.trans (row x y)

namespace CyclicAction
variable (T : CyclicAction a η r)

theorem multiplied (x y z : V K) :
    T.P (T.τ.symm (T.P x (T.τ y))) z = T.P x (T.P y z) := by
  obtain ⟨t,rfl⟩ := T.τ.surjective z
  rw [T.exchange,T.τ.apply_symm_apply,T.commute t x,T.exchange y t]

def product : V K →ₗ[K] End K (V K) where
  toFun v := T.τ.symm.toLinearMap.comp ((T.P v).comp T.τ.toLinearMap)
  map_add' := by intros;rw [map_add,LinearMap.add_comp,LinearMap.comp_add]
  map_smul' := by intros;rw [map_smul,LinearMap.smul_comp,LinearMap.comp_smul];rfl

theorem right (x y : V K) : T.τ (T.product x y) = T.P x (T.τ y) :=
  T.τ.apply_symm_apply _

theorem product_comm (x y z : V K) :
    T.product x (T.product y z) = T.product y (T.product x z) := by
  apply T.τ.injective
  rw [T.right,T.right,T.right,T.right,T.commute]

theorem ker_stable (b : V K) (x : V K) :
    (T.P.flip b).ker ≤ (T.P.flip b).ker.comap (T.product x) := by
  intro y hy
  change T.P y b = 0 at hy
  change T.P (T.τ.symm (T.P x (T.τ y))) b = 0
  rw [T.multiplied,hy,map_zero]

theorem inside {H : Submodule K (V K)} (stable : ∀ x, H ≤ H.comap (T.product x))
    (hx : x ∈ H) (b : V K) : T.P x b ∈ H.map T.τ.toLinearMap := by
  obtain ⟨z,rfl⟩ := T.τ.surjective b
  exact ⟨_,stable z hx,(T.right _ _).trans (T.exchange _ _)⟩

end CyclicAction

section
variable [IsAlgClosed K] (P : V K →ₗ[K] End K (V K))
  (comm : ∀ x y z, P x (P y z) = P y (P x z))
  (H : Submodule K (V K)) (stable : ∀ x, H ≤ H.comap (P x))
  (dim : 2 ≤ finrank K H)
include comm stable dim

theorem invariant_smaller : ∃ U : Submodule K (V K), U ≤ H ∧
    (∀ x, U ≤ U.comap (P x)) ∧ finrank K U + 1 = finrank K H := by
  let T : V K →ₗ[K] End K H :=
    { toFun := fun x => (P x).restrict (fun _ h => stable x h)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        exact Subtype.ext (DFunLike.congr_fun (map_add P x y) z.val)
      map_smul' := by
        intro k x
        apply LinearMap.ext
        intro z
        exact Subtype.ext (DFunLike.congr_fun (map_smul P k x) z.val) }
  let A : V K →ₗ[K] End K (Dual K H) :=
    { toFun := fun x => (T x).dualMap
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro l
        apply LinearMap.ext
        intro z
        change l (T (x+y) z) = l (T x z) + l (T y z)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro k x
        apply LinearMap.ext
        intro l
        apply LinearMap.ext
        intro z
        change l (T (k • x) z) = k • l (T x z)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have swap (x y l) : A x (A y l) = A y (A x l) := by
    apply LinearMap.ext
    intro z
    exact congrArg l (show T y (T x z) = T x (T y z) from Subtype.ext (comm y x z.val))
  let _ : Nontrivial (Dual K H) := Module.nontrivial_of_finrank_pos
    (by rw [Subspace.dual_finrank_eq];omega : 0 < finrank K (Dual K H))
  obtain ⟨l,ln,common⟩ := Five39.common_row A swap inferInstance
  refine ⟨l.ker.map H.subtype,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact v.property
  · rintro x _ ⟨v,hv,rfl⟩
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp
      (common (show A x l ∈ (A.flip l).range from ⟨x,rfl⟩))
    refine ⟨T x v,?_,rfl⟩
    change (A x l) v = 0
    rw [← hk,LinearMap.smul_apply,LinearMap.mem_ker.mp hv,smul_zero]
  rw [Submodule.finrank_map_subtype_eq,add_comm]
  have size := l.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero ln),finrank_top,finrank_self] at size

theorem invariant_two : ∃ U : Submodule K (V K), U ≤ H ∧
    (∀ x, U ≤ U.comap (P x)) ∧ finrank K U = 2 := by
  classical
  have ex : ∃ n, ∃ U : Submodule K (V K), U ≤ H ∧
      (∀ x, U ≤ U.comap (P x)) ∧ 2 ≤ finrank K U ∧ finrank K U = n :=
    ⟨_,H,le_rfl,stable,dim,rfl⟩
  obtain ⟨U,sub,grow,low,eq⟩ := Nat.find_spec ex
  refine ⟨U,sub,grow,?_⟩
  by_contra bad
  obtain ⟨L,inc,keep,d⟩ := invariant_smaller P comm U grow low
  have le := Nat.find_min' ex ⟨L,inc.trans sub,keep,by omega,rfl⟩
  omega

end

end
end Length39.Three

#print axioms Length39.Three.RegularCase.cyclic

