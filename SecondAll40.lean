module

public import Prolong40
public import FiveThree40
public import MovingChart40

@[expose] public section

/-! The physical span as a map on the three-dimensional hyperplane.
Its kernel is the orthogonal of the first product. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes
namespace Second
open High39.Growth
variable (a : Square K I) (η : V K)

abbrev F (η : V K) := coordinateHyperplane η

def atom (i : I) : F η →ₗ[K] M4 K :=
  (vecMulVecBilin K K (pts a η i)).comp ((a.V i).vecMulLinear.domRestrict (F η))

def measure : (I → K) →ₗ[K] F η →ₗ[K] M4 K :=
  Fintype.linearCombination K (atom a η)

abbrev betaOut := Fintype.linearCombination K a.V

theorem row (x : I → K) (u : V K) (h : F η) :
    u ᵥ* measure a η x h = h.val ᵥ* betaOut a (words a η u * x) := by
  rw [measure,betaOut,Fintype.linearCombination_apply,Fintype.linearCombination_apply,
    LinearMap.sum_apply,vecMul_sum,vecMul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,vecMul_smul,vecMul_smul,Pi.mul_apply,words_apply]
  change x i • (u ᵥ* vecMulVec (pts a η i) (h.val ᵥ* a.V i)) = _
  rw [vecMul_vecMulVec,mul_smul,smul_comm]

theorem beta_gamma (B C : M4 K) :
    betaOut a (a.toCoefficients.alpha B * a.toCoefficients.gamma C) = B * C := by
  rw [a.rotate.rotate.exact_formula,betaOut,Fintype.linearCombination_apply,Coefficients.evaluate]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.alpha B i * a.toCoefficients.gamma C i) • a.V i =
    (a.toCoefficients.gamma C i * a.toCoefficients.alpha B i) • a.V i
  rw [mul_comm]

theorem pure_measure (d : Rank344.D a η) (r t : V K) (hy : η ≠ 0) (h : F η) :
    measure a η (a.toCoefficients.alpha (vecMulVec t r) * d.val) h =
      (h.val ⬝ᵥ t) • Cubic.matrix a η d r := by
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro u
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
    row,mul_left_comm,← Cubic.evaluate,beta_gamma,vecMulVec_mul,vecMul_vecMulVec,
    vecMul_smul,Cubic.symmetric a η hy]

theorem output_ker : a.toCoefficients.gamma.range ≤ (measure a η).ker := by
  rintro _ ⟨C,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro h
  apply rowLinearEquiv.injective
  rw [LinearMap.zero_apply,map_zero]
  apply LinearMap.ext
  intro u
  rw [rowLinearEquiv_apply,vecMulLinear_apply,row]
  change h.val ᵥ* betaOut a (a.toCoefficients.alpha (vecMulVec η u) * a.toCoefficients.gamma C) = 0
  rw [beta_gamma,vecMulVec_mul,vecMul_vecMulVec,dotProduct_comm,
    show η ⬝ᵥ h.val = 0 from h.property,zero_smul]

theorem all_pure (hy : η ≠ 0) (t : V K) (C : M4 K) (hC : C ∈ Rank344.Phys a η) :
    ∃ x, ∀ h : F η, measure a η x h = (h.val ⬝ᵥ t) • C := by
  rw [Rank344.Phys,a.conductorPhysicalSpace_eq_span_hyperplane η hy] at hC
  induction hC using Submodule.span_induction with
  | mem X h =>
    obtain ⟨⟨d,r⟩,rfl⟩ := h
    refine ⟨_,fun h => (pure_measure a η d r t hy h).trans ?_⟩
    congr 1
    apply a.gamma_injective
    rw [Cubic.evaluate,a.gamma_conductorMatrix]
    rfl
  | zero => exact ⟨0,fun h => by rw [map_zero,LinearMap.zero_apply,smul_zero]⟩
  | add X Y _ _ e d =>
    obtain ⟨x,hx⟩ := e
    obtain ⟨y,hy⟩ := d
    exact ⟨x+y,fun h => by rw [map_add,LinearMap.add_apply,hx,hy,smul_add]⟩
  | smul r X _ e =>
    obtain ⟨x,hx⟩ := e
    exact ⟨r • x,fun h => by rw [map_smul,LinearMap.smul_apply,hx,smul_comm]⟩

end Second
end
end Length39
#print axioms Length39.Second.all_pure

/-! Record the loss on taking the quotient by the physical first product. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second
variable (a : Square K I) (η : V K)

abbrev Phys (a : Square K I) (η : V K) := Rank344.Phys a η
abbrev Remainder (a : Square K I) (η : V K) := F η →ₗ[K] (M4 K ⧸ Phys a η)

def residual : (I → K) →ₗ[K] Remainder a η :=
  (((Phys a η).mkQ).compRight K).comp (measure a η)

theorem ker_res (x : I → K) :
    x ∈ (residual a η).ker ↔ ∀ h, measure a η x h ∈ Phys a η := by
  rw [LinearMap.mem_ker]
  exact ⟨fun e h => (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun e h),
    fun e => LinearMap.ext fun h => (Submodule.Quotient.mk_eq_zero _).mpr (e h)⟩

theorem enlarge (hy : η ≠ 0) :
    finrank K (measure a η).ker + 3 * finrank K (Rank344.E a η) ≤ finrank K (residual a η).ker := by
  let E := Phys a η
  let _ : AddCommGroup E := Submodule.addCommGroup (R:=K) (M:=M4 K) _
  let S := (residual a η).ker
  let L := (measure a η).ker
  have incl : L ≤ S := by
    intro x hx
    apply (ker_res a η x).mpr
    intro h
    rw [LinearMap.mem_ker.mp hx,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  let D : (F η →ₗ[K] E) →ₗ[K] F η →ₗ[K] M4 K := E.subtype.compRight K
  have inj : Function.Injective D := by
    intro A B e
    exact LinearMap.ext fun h => Subtype.ext (DFunLike.congr_fun e h)

  have sub : D.range ≤ S.map (measure a η) := by
    rintro _ ⟨A,rfl⟩
    obtain ⟨B,hB⟩ := A.exists_extend
    choose x hx using fun i : Fin 4 => all_pure a η hy (Pi.single i 1)
      (B (Pi.single i 1)).val (B (Pi.single i 1)).property
    have eq : measure a η (∑ i, x i) = D A := by
      apply LinearMap.ext
      intro h
      rw [map_sum,LinearMap.sum_apply]
      simp_rw [hx,dotProduct_single,mul_one]
      have val : ∑ i, h.val i • Pi.single i (1:K) = h.val := by
        ext j; simp [Finset.sum_apply,Pi.single_apply]
      have eb : B h.val = A h := DFunLike.congr_fun hB h
      change _ = (A h).val
      rw [← eb]
      conv_rhs => rw [← val,map_sum]
      simp
    refine ⟨_,(ker_res a η _).mpr ?_,eq⟩
    intro h
    rw [eq]
    exact (A h).property
  have low := Submodule.finrank_mono sub
  have df : finrank K (F η) = 3 := Nat.add_right_cancel (hyper_dim _ hy)
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap,df] at low
  have de : finrank K E = finrank K (Rank344.E a η) := Rank344.dim_phys _ _
  have hi := count_kernel (measure a η) S
  rw [inf_eq_right.mpr incl,add_comm] at hi
  rw [de] at low
  exact (Nat.add_le_add_left low _).trans_eq hi

end Second
end
end Length39
#print axioms Length39.Second.enlarge

/-! The dimension of the alternating quotient can be computed from three
kernels. This avoids choosing a basis for the exterior-square target. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second
variable (a : Square K I) (η : V K)

def jet {X : Type*} [AddCommGroup X] [Module K X]
    (T : (I → K) →ₗ[K] X) : (I → K) →ₗ[K] V K →ₗ[K] X where
  toFun x := T.comp ((LinearMap.mulRight K x).comp (words a η))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change T (words a η u * (x+y)) = T (words a η u*x) + T (words a η u*y)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change T (words a η u * (c • x)) = c • T (words a η u*x)
    rw [mul_smul_comm,map_smul]

abbrev firstPass := jet a η (measure a η)
abbrev secondPass := jet a η (residual a η)

theorem kernel_price (hy : η ≠ 0) :
    finrank K (firstPass a η).ker + 64 ≤
      finrank K (Rank344.D a η) + 4 * finrank K (measure a η).ker := by
  let N := FirstFlags.outputs a
  let L := (measure a η).ker
  let U := (firstPass a η).ker
  let R := FirstFlags.diff a η
  have sub : N ≤ L := output_ker _ _
  have h := count_kernel N.mkQ L
  rw [Submodule.ker_mkQ,inf_eq_right.mpr sub,
    show finrank K N = 16 by rw [show N = a.toCoefficients.gamma.range from rfl,
      a.finrank_range_gamma,Fintype.card_fin]] at h
  let Q := L.map N.mkQ
  let T : U →ₗ[K] V K →ₗ[K] Q :=
    { toFun := fun x => (R x.val).codRestrict Q (fun v =>
        ⟨words a η v * x.val,DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) v,rfl⟩)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_add R x.val y.val) v)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_smul R c x.val) v) }
  have ker : T.ker.map U.subtype ≤ R.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun v =>
      congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp hx) v))
  have k := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq,show R.ker = Rank344.D a η from FirstFlags.diff_ker hy] at k
  have upper := Submodule.finrank_le T.range
  rw [Module.finrank_linearMap,show finrank K (V K) = 4 by simp [V]] at upper
  have sum := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=U) (V₂:=V K →ₗ[K] Q) T
  change finrank K U + 64 ≤ finrank K (Rank344.D a η) + 4 * finrank K L
  change finrank K Q + 16 = finrank K L at h
  omega

theorem symmetric (x : I → K) (h : F η) (u v : V K) :
    u ᵥ* firstPass a η x v h = v ᵥ* firstPass a η x u h := by
  change u ᵥ* measure a η (words a η v * x) h = v ᵥ* measure a η (words a η u * x) h
  rw [row,row,mul_left_comm]

theorem second_price (hy : η ≠ 0) :
    finrank K (secondPass a η).ker ≤ finrank K (firstPass a η).ker +
      3 * finrank K (prolong (Phys a η)) := by
  let U := (secondPass a η).ker
  let H := prolong (Phys a η)
  let _ : AddCommGroup H := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] M4 K) _
  let R := firstPass a η
  have good (x : U) (h : F η) : (R x.val).flip h ∈ H := by
    apply (mem_prolong).mpr
    refine ⟨fun v => ?_,symmetric a η x.val h⟩
    have hr : words a η v * x.val ∈ (residual a η).ker :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) v
    exact (ker_res a η _).mp hr h
  let T : U →ₗ[K] F η →ₗ[K] H :=
    { toFun := fun x => (R x.val).flip.codRestrict H (good x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro h
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        exact DFunLike.congr_fun (DFunLike.congr_fun (map_add R x.val y.val) v) h
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro h
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        exact DFunLike.congr_fun (DFunLike.congr_fun (map_smul R c x.val) v) h }
  have ker : T.ker.map U.subtype ≤ R.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun v => LinearMap.ext fun h =>
      DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp hx) h)) v)
  have k := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at k
  have upper := Submodule.finrank_le T.range
  rw [Module.finrank_linearMap,show finrank K (F η) = 3 from Nat.add_right_cancel (hyper_dim _ hy)] at upper
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=U) (V₂:=F η →ₗ[K] H) T
  exact h.ge.trans ((Nat.add_le_add upper k).trans_eq (Nat.add_comm _ _))

end Second
end
end Length39
#print axioms Length39.Second.kernel_price
#print axioms Length39.Second.second_price

/-! The alternating quotient is the space of linear families of residual
readings modulo the families produced by the second product. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second
variable (a : Square K I) (η : V K)

abbrev Family := V K →ₗ[K] Remainder a η
local instance remGroup : AddCommGroup (Remainder a η) := LinearMap.addCommGroup
local instance famGroup : AddCommGroup (Family a η) := LinearMap.addCommGroup
abbrev images : Submodule K (Family a η) := (secondPass a η).range
abbrev Target := Family a η ⧸ images a η

def embed : (V K →ₗ[K] (residual a η).range) →ₗ[K] Family a η :=
  (residual a η).range.subtype.compRight K

abbrev space : Submodule K (Target a η) :=
  (embed a η).range.map (images a η).mkQ

def delta : V K →ₗ[K] (I → K) →ₗ[K] Target a η where
  toFun q := ((images a η).mkQ.comp (tensor q)).comp (residual a η)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem lies (q : V K) : (delta a η q).range ≤ space a η := by
  rintro _ ⟨x,rfl⟩
  refine ⟨_,⟨(dotProductBilin K K q).smulRight ((residual a η).rangeRestrict x),rfl⟩,?_⟩
  rfl

theorem space_bound (hy : η ≠ 0) (hr : Fintype.card I = 39) :
    finrank K (space a η) + 12 * finrank K (Rank344.E a η) ≤
      53 + finrank K (Rank344.D a η) + 3 * finrank K (prolong (Phys a η)) := by
  let T := residual a η
  let J := secondPass a η
  let E := embed a η
  have sub : J.range ≤ E.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨T.rangeRestrict.comp ((LinearMap.mulRight K x).comp (words a η)),?_⟩
    rfl

  have k := count_kernel (K:=K) (X:=Family a η) (Z:=Target a η) (images a η).mkQ E.range
  rw [Submodule.ker_mkQ,inf_eq_right.mpr sub] at k
  have cap := LinearMap.finrank_range_le E
  rw [Module.finrank_linearMap,show finrank K (V K) = 4 by simp [V]] at cap
  have d₁ := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Remainder a η) T
  have d₂ := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Family a η) J
  rw [Module.finrank_fintype_fun_eq_card,hr] at d₁ d₂
  have a₁ := kernel_price a η hy
  have a₂ := second_price a η hy
  have a₃ := enlarge a η hy
  change finrank K (space a η) + finrank K J.range = finrank K E.range at k
  have step : finrank K (space a η) + 39 ≤ 4 * finrank K T.range + finrank K J.ker := by
    rw [← d₂,← Nat.add_assoc,k]
    exact Nat.add_le_add_right cap _
  unfold J T at step
  unfold T at d₁
  omega

end Second
end
end Length39
#print axioms Length39.Second.space_bound

/-! A two-dimensional alternating quotient forces a common polar row
on every maximal-rank chart. -/
namespace Length39.Second
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]



variable [FiniteDimensional K Y]
variable (A : V K →ₗ[K] X →ₗ[K] Y)
def Peak (f : V K) := ∀ q, finrank K (A q).range ≤ finrank K (A f).range

theorem peak_open :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ f ∈ T, Peak A f := by
  classical
  have ex : ∃ m, ∃ q, finrank K (A q).ker = m := ⟨_,0,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec ex
  refine ⟨_,kernel_open A (Nat.find ex),⟨q,hq.le⟩,?_⟩
  intro f hf u
  change finrank K (A f).ker ≤ Nat.find ex at hf
  have h := hf.trans (Nat.find_min' ex ⟨u,rfl⟩)
  have := (A u).finrank_range_add_finrank_ker
  have := (A f).finrank_range_add_finrank_ker
  omega

variable {A} {f : V K}

theorem peak_move [Infinite K] (peak : Peak A f) (q : V K) (x : X) (zero : A f x = 0) :
    A q x ∈ (A f).range := by
  apply Small.tangent (A f) (A q) _ _ zero
  intro t
  rw [← map_smul,← map_sub]
  exact peak _

theorem common_row [Infinite K] (peak : Peak A f) (S : Submodule K Y)
    (small : finrank K S ≤ 2) (sub : ∀ q, (A q).range ≤ S) (fn : f ≠ 0) :
    ∃ u : V K, u ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∀ q : V K, q ⬝ᵥ u = 0 → (A q).range ≤ (A f).range := by
  by_cases all : ∀ q, (A q).range ≤ (A f).range
  · have size : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
    obtain ⟨u,hu,un⟩ := (coordinateHyperplane f).ne_bot_iff.mp
      (Submodule.one_le_finrank_iff.mp (by omega))
    exact ⟨u,un,hu,fun q _ => all q⟩
  push Not at all
  obtain ⟨g,hg⟩ := all
  obtain ⟨_,⟨x,rfl⟩,out⟩ := Set.not_subset.mp hg
  let L := (A f).range
  have nz : A f x ≠ 0 := fun he => out (peak_move peak g x he)
  have pos := Submodule.one_le_finrank_iff.mpr (L.ne_bot_iff.mpr ⟨_,⟨x,rfl⟩,nz⟩)
  have low := Submodule.finrank_lt_finrank_of_lt (show L < S from
    lt_of_le_not_ge (sub f) (fun back => out (back (sub g ⟨x,rfl⟩))))
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show A f x ∈ L from ⟨x,rfl⟩))
    (by rw [finrank_span_singleton nz];omega)
  obtain ⟨φ,nzφ,zero⟩ := Submodule.exists_le_ker_of_notMem (show A g x ∉ L from out)
  let W := S ⊓ φ.ker
  have lt := Submodule.finrank_lt_finrank_of_lt (show W < S from lt_of_le_not_ge inf_le_left
    (fun back => nzφ (back (sub g ⟨x,rfl⟩)).2))
  have yes : L = W := Submodule.eq_of_le_of_finrank_le (le_inf (sub f) zero) (by omega)
  let u := (dotProductEquiv K (Fin 4)).symm (φ.comp (A.flip x))
  have val (q : V K) : q ⬝ᵥ u = φ (A q x) :=
    (dotProduct_comm _ _).trans
      (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply (φ.comp (A.flip x))) q)
  have un : u ≠ 0 := fun e => nzφ ((val g).symm.trans (by rw [e,dotProduct_zero]))
  refine ⟨u,un,(val f).trans (zero ⟨x,rfl⟩),?_⟩
  intro q hq
  have inside : A q x ∈ L := yes.ge ⟨sub q ⟨x,rfl⟩,(val q).symm.trans hq⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show A f z ∈ L from ⟨z,rfl⟩))
  have h := peak_move peak q (z-c • x) (by rw [map_sub,map_smul,hc,sub_self])
  rw [map_sub,map_smul] at h
  exact (Submodule.sub_mem_iff_left L (L.smul_mem _ inside)).mp h

end
end Length39.Second
#print axioms Length39.Second.common_row

/-! Alternating one more time. A physical column of the projected second
conductor symmetrizes the full first product on the incident hyperplane. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second

def col (a : Square K I) (η : V K) (z : I → K) (y : V K) : End K (V K) :=
  High39.Last.column a η z y

def Compatible (a : Square K I) (η f : V K) (T : End K (V K)) : Prop :=
  ∀ C ∈ Phys a η, ∀ u v : V K, f ⬝ᵥ u = 0 → f ⬝ᵥ v = 0 →
    (u ᵥ* C) ⬝ᵥ T v = (v ᵥ* C) ⬝ᵥ T u

variable {z : I → K}

theorem switch (d : Rank344.D a η) (hz : z ∈ atZ a η f)
    (u v : V K) (hu : f ⬝ᵥ u = 0) (hv : f ⬝ᵥ v = 0) :
    Cubic.matrix a η d u * block a η z v = Cubic.matrix a η d v * block a η z u := by
  rw [a.rotate.exact_formula, a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (block a η z v) i *
    a.toCoefficients.gamma (Cubic.matrix a η d u) i) • a.U i =
    (a.toCoefficients.beta (block a η z u) i *
    a.toCoefficients.gamma (Cubic.matrix a η d v) i) • a.U i
  rw [block_beta a η hz hv,block_beta a η hz hu,Cubic.evaluate,Cubic.evaluate]
  simp only [Pi.mul_apply]
  congr 1
  ring

theorem compatible (hn : η ≠ 0) (hz : z ∈ atZ a η f) (y : V K) :
    Compatible a η f (col a η z y) := by
  intro C hc u v hu hv
  rw [Phys,Rank344.Phys,a.conductorPhysicalSpace_eq_span_hyperplane η hn] at hc
  induction hc using Submodule.span_induction with
  | mem X h =>
    obtain ⟨⟨d,r⟩,rfl⟩ := h
    have eq : a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η r) =
        Cubic.matrix a η d r := by
      apply a.gamma_injective
      rw [a.gamma_conductorMatrix,Cubic.evaluate]
      rfl
    dsimp only
    rw [eq]
    change (u ᵥ* Cubic.matrix a η d r) ⬝ᵥ (block a η z v *ᵥ y) =
      (v ᵥ* Cubic.matrix a η d r) ⬝ᵥ (block a η z u *ᵥ y)
    rw [Cubic.symmetric a η hn d u,Cubic.symmetric a η hn d v,
      dotProduct_mulVec,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,switch d hz u v hu hv]
  | zero => simp
  | add X Y _ _ hx hy => rw [vecMul_add,vecMul_add,add_dotProduct,add_dotProduct,hx,hy]
  | smul r X _ hx => rw [vecMul_smul,vecMul_smul,smul_dotProduct,smul_dotProduct,hx]

open Length39.Projected
theorem has_col [Infinite K] (A : Data a η S n) (hf : f ∈ S) (pos : 1 ≤ n) :
    ∃ T : End K (V K), Compatible a η f T ∧ ∃ u : V K, f ⬝ᵥ u = 0 ∧ T u ≠ 0 := by
  obtain ⟨z,hz,zn⟩ := (atZ a η f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (pos.trans_eq (A.win.dim f hf).symm))
  obtain ⟨u,_,_,_,_,live,_,uf,_⟩ := pair_of_units A.win A.size hf
  have hu : f ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans uf
  have ne : block a η z u ≠ 0 := by
    intro e
    have hb := block_beta a η hz hu
    rw [e,map_zero] at hb
    exact zn (funext fun i => (mul_eq_zero.mp (congrFun hb.symm i)).resolve_left (live i))
  have hit : ∃ y : V K, block a η z u *ᵥ y ≠ 0 := by
    by_contra! all
    exact ne (by ext i j;simpa using congrFun (all (Pi.single j 1)) i)
  obtain ⟨y,hy⟩ := hit
  exact ⟨_,compatible A.win.prep.hη hz y,u,hu,hy⟩

end Second
end
end Length39
#print axioms Length39.Second.has_col

/-! Lifting a direction in the image of the map at a center gives
symmetry on every two-plane annihilated by both directions. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second
attribute [local instance] remGroup famGroup
variable {q u' v w : V K} {T : End K (V K)}

theorem lifted {x : I → K} (h : delta a η q x ∈ (delta a η f).range) :
    ∃ z : I → K, ∀ w : V K, f ⬝ᵥ w = 0 → ∀ t : F η,
      firstPass a η z w t - (q ⬝ᵥ w) • measure a η x t ∈ Phys a η := by
  obtain ⟨y,hy⟩ := h
  have eq : tensor q (residual a η x) - tensor f (residual a η y) ∈ images a η := by
    exact (Submodule.Quotient.mk_eq_zero _).mp (by
      change (images a η).mkQ _ = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hy.symm)
  obtain ⟨z,hz⟩ := eq
  refine ⟨z,?_⟩
  intro w hw t
  have e := DFunLike.congr_fun hz w
  change residual a η (words a η w * z) =
    (q ⬝ᵥ w) • residual a η x - (f ⬝ᵥ w) • residual a η y at e
  rw [hw,zero_smul,sub_zero] at e
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (Phys a η).mkQ _ = 0
  rw [map_sub,map_smul]
  exact sub_eq_zero.mpr (DFunLike.congr_fun e t)

theorem pair_symmetry (good : Compatible a η f T) (fu : f ⬝ᵥ u' = 0)
    (fv : f ⬝ᵥ v = 0) (fw : f ⬝ᵥ w = 0) (qu : q ⬝ᵥ u' = 0)
    (qv : q ⬝ᵥ v = 0) (qw : q ⬝ᵥ w ≠ 0) (x : I → K)
    (h : delta a η q x ∈ (delta a η f).range) (t : F η) :
    (u' ᵥ* measure a η x t) ⬝ᵥ T v = (v ᵥ* measure a η x t) ⬝ᵥ T u' := by
  obtain ⟨z,hz⟩ := lifted h
  have hu := hz _ fu t
  have hv := hz _ fv t
  rw [qu,zero_smul,sub_zero] at hu
  rw [qv,zero_smul,sub_zero] at hv
  have eq : (u' ᵥ* firstPass a η z w t) ⬝ᵥ T v = (v ᵥ* firstPass a η z w t) ⬝ᵥ T u' := by
    rw [symmetric a η z t u' w,good _ hu w v fw fv,symmetric a η z t v u',
      good _ hv u' w fu fw,symmetric a η z t w v]
  have both := good _ (hz w fw t) u' v fu fv
  rw [vecMul_sub,vecMul_sub,vecMul_smul,vecMul_smul,sub_dotProduct,sub_dotProduct,
    smul_dotProduct,smul_dotProduct,eq] at both
  exact smul_right_injective (M:=K) qw (sub_right_inj.mp both)

theorem coordinate_symmetry (good : Compatible a η f T) (fn : f ≠ 0)
    (fu : f ⬝ᵥ u' = 0) (fv : f ⬝ᵥ v = 0)
    (all : ∀ q : V K, q ⬝ᵥ u' = 0 → (delta a η q).range ≤ (delta a η f).range)
    (h : F η) (i : I) :
    words a η u' i * ((h.val ᵥ* a.V i) ⬝ᵥ T v) =
      words a η v i * ((h.val ᵥ* a.V i) ⬝ᵥ T u') := by
  classical
  let L := Submodule.span K ({u',v} : Set (V K))
  have d : finrank K L ≤ 2 := by
    have le := finrank_span_le_card (R:=K) ({u',v} : Set (V K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at le
    exact le.trans ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  have notin : ¬ coordinateHyperplane f ≤ L := by
    intro sub
    have sz := (Submodule.finrank_mono sub).trans d
    have df := hyper_dim _ fn
    omega
  obtain ⟨w,hw,out⟩ := Set.not_subset.mp notin
  obtain ⟨q,hwq,zero⟩ := separate_row L w out
  have qu : q ⬝ᵥ u' = 0 := (dotProduct_comm _ _).trans
    (zero u' (Submodule.subset_span (by simp)))
  have qv : q ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans
    (zero v (Submodule.subset_span (by simp)))
  have e := pair_symmetry good fu fv hw qu qv (by rw [dotProduct_comm];exact hwq)
    (Pi.single i 1) (all q qu ⟨_,rfl⟩) h
  have one : measure a η (Pi.single i 1) = atom a η i := by
    simp [measure,Fintype.linearCombination_apply,Pi.single_apply]
  rw [one] at e
  change (u' ᵥ* vecMulVec (pts a η i) (h.val ᵥ* a.V i)) ⬝ᵥ T v =
    (v ᵥ* vecMulVec (pts a η i) (h.val ᵥ* a.V i)) ⬝ᵥ T u' at e
  rw [vecMul_vecMulVec,vecMul_vecMulVec,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at e
  rw [words_apply,words_apply]
  exact e

end Second
end
end Length39
#print axioms Length39.Second.coordinate_symmetry

/-! The common row identity makes every nonzero compatible column
map injective on the hyperplane. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second
attribute [local instance] remGroup famGroup
variable {T : End K (V K)} {v : V K}

def Relation (a : Square K I) (η : V K) (T : End K (V K)) (r v : V K) : Prop :=
  ∀ h ∈ coordinateHyperplane η, ∀ i,
    words a η r i * ((h ᵥ* a.V i) ⬝ᵥ T v) = words a η v i * ((h ᵥ* a.V i) ⬝ᵥ T r)

theorem Relation.swap (h : Relation a η T r v) : Relation a η T v r :=
  fun z hz i => (h z hz i).symm

theorem Relation.propagate (h : Relation a η T r v) (p : Prepared a η)
    (rn : r ≠ 0) (tr : T r = 0) : T v = 0 := by
  have df : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ p.hη)
  obtain ⟨y,hy,yn⟩ := (coordinateHyperplane η).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp
    (by omega))
  have nz : words a η r ≠ 0 := fun e =>
    rn (words_injective a η p.hη (e.trans (map_zero _).symm))
  have mem : a.toCoefficients.beta (vecMulVec (T v) y) ∈ B0 a η := by
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hy
  have zero : words a η r * a.toCoefficients.beta (vecMulVec (T v) y) = 0 := by
    funext i
    have e := h y hy i
    rw [tr,dotProduct_zero,mul_zero] at e
    change words a η r i * trace (a.V i * vecMulVec (T v) y) = 0
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
    exact e
  have e := (p.hnz _ (words_mem a η r) _ mem zero).resolve_left nz
  exact ((outerProduct_eq_zero_iff _ _).mp
    (a.beta_injective (e.trans (map_zero _).symm))).resolve_right yn

theorem active_polar [Infinite K] (A : Data a η S n)
    (pos : 1 ≤ n) (hf : f ∈ S) (peak : Peak (delta a η) f)
    (small : finrank K (space a η) ≤ 2) :
    ∃ u ∈ coordinateHyperplane f, u ≠ 0 ∧ ∃ R : End K (V K),
      Function.Injective (R.domRestrict (coordinateHyperplane f)) ∧
      ∀ v ∈ coordinateHyperplane f, ∀ h ∈ coordinateHyperplane η, ∀ i,
        words a η u i * ((h ᵥ* a.V i) ⬝ᵥ R v) =
          words a η v i * ((h ᵥ* a.V i) ⬝ᵥ R u) := by
  have fn := (A.win.center _ hf).1
  obtain ⟨u,un,hu,all⟩ := common_row peak _ small (lies a η) fn
  obtain ⟨T,good,w,fw,wn⟩ := has_col A hf pos
  have rel (v : V K) (hv : f ⬝ᵥ v = 0) : Relation a η T u v :=
    fun h hh => coordinate_symmetry good fn hu hv all ⟨h,hh⟩
  refine ⟨u,hu,un,T,?_,fun v hv => rel v hv⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra xn
  have x0 : x.val ≠ 0 := fun e => xn (Subtype.ext e)
  have tu := (rel x.val x.property).swap.propagate A.win.prep x0 hx
  exact wn ((rel w fw).propagate A.win.prep un tu)

end Second
end
end Length39
#print axioms Length39.Second.active_polar
