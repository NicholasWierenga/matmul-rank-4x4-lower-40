module

public import FiveOmit40
public import FiveHyper40
public import FiveSymmetric40
public import FiveRowSpace40
public import FiveSkew40
public import FivePlaneCap40
public import ActiveAll40
public import FiveChart40

@[expose] public section

/-! Keep track of the missing positions when taking support of
a simple row pair. The possible loss drops from one to zero
when the maximal three positions were removed. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

section
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (u v : P3 K)
variable (p : rowPairs a η J u v)

theorem punctured_support (pn : p ≠ 0) (c d : K) (hp : c • p.val.1+d • p.val.2 = 0)
    (r : V K) (mem : simpleRows p r ∈ (bothRows a η J u v).range) :
    r ∈ groupCore a ({i | word a η J (c • u+d • v) i = 0} \ omitted a η J u v) := by
  obtain ⟨w,hy⟩ := mem
  have hu : cu a η J u v w = vecMulVec r p.val.1 := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
    exact congrArg Prod.fst (congrArg Subtype.val (DFunLike.congr_fun hy x))
  have hv : cv a η J u v w = vecMulVec r p.val.2 := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
    exact congrArg Prod.snd (congrArg Subtype.val (DFunLike.congr_fun hy x))
  have zero : word a η J (c • u+d • v)*w.val = 0 := by
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,
      ← gamma_u a η J u v,← gamma_v a η J u v,hu,hv,
      ← map_smul,← map_smul,← map_add,← vecMulVec_smul,← vecMulVec_smul,
      ← vecMulVec_add,hp,vecMulVec_zero,map_zero]
  have kill (i : I) (hi : i ∉ ({i | word a η J (c • u+d • v) i = 0} \ omitted a η J u v)) :
      (word a η J u i * w.val i = 0) ∧ (word a η J v i * w.val i = 0) := by
    by_cases o : i ∈ omitted a η J u v
    · rw [o.1,o.2,zero_mul]
      exact ⟨rfl,rfl⟩
    have z : w.val i = 0 := (mul_eq_zero.mp (congrFun zero i)).resolve_left
      (fun h => hi ⟨h,o⟩)
    rw [z,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  by_cases h : p.val.1 ≠ 0
  · apply simple_in_core _ _ _ _ h
    intro i hi
    rw [← hu,gamma_u,Pi.mul_apply]
    exact (kill i hi).1
  have n : p.val.2 ≠ 0 := fun e => pn (Subtype.ext (Prod.ext (not_not.mp h) e))
  apply simple_in_core _ _ _ _ n
  intro i hi
  rw [← hv,gamma_v,Pi.mul_apply]
  exact (kill i hi).2
end

theorem simple_cap [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (mx : Maximal a η) (ind : Independent u v)
    (p : rowPairs a η J u v) (pn : p ≠ 0)
    (c d : K) (nz : c ≠ 0 ∨ d ≠ 0) (rel : c • p.val.1 + d • p.val.2 = 0) :
    finrank K ((bothRows a η J u v).range.comap (simpleRows p)) ≤
      if (omitted a η J u v).ncard = 3 then 0 else 1 := by
  let G := {i | word a η J (c • u + d • v) i = 0}
  let O := omitted a η J u v
  have sub : O ⊆ G := by
    intro i hi
    change word a η J (c • u + d • v) i = 0
    rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      hi.1,hi.2,smul_zero,smul_zero,zero_add]
  have e := (small_span a η J (rows_inj _ _ rd.core.hR) rd.core.hg G _ (ind.combo _ _ nz)
    (fun _ h => h)).2
  split
  · next three =>
    have h := core_omit rect rd.nonzero hr mx G O e sub three
    rw [← h]
    exact Submodule.finrank_mono (fun r hr => punctured_support a η J u v p pn c d rel r hr)
  exact (Submodule.finrank_mono (show (bothRows a η J u v).range.comap (simpleRows p) ≤
    groupCore a G from fun r h => simple_support a η J u v p pn c d rel r h)).trans
    (Four.group_small rd.nonzero hr mx e)

end
end Length39.FiveFour

#print axioms Length39.FiveFour.simple_cap

/-! Every projected first word vanishes after projection on the
plane of arguments blocked by a fixed nonzero row. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

abbrev Row (a : Square K I) (η : V K) (J : Chart K) := sight (family a η J)

structure Section (a : Square K I) (η f b : V K) (J : Chart K) (R : Test K) : Prop where
  rect : RectBound K 3 33
  rd : Ready a η J R f
  hr : Fintype.card I = 39
  mx : Maximal a η
  pos : 0 < finrank K (D3 a η J)
  size : finrank K (Z3 a η J) = 5
  high : HighRows a η J
  bn : b ≠ 0
  dim : finrank K ((Row a η J).flip b).ker = 2

theorem row_zero (u : P3 K) : Row a η J u b = 0 ↔ b ∈ blocked (family a η J) u := by
  rw [← sight_kernel,LinearMap.mem_ker]

omit [Fintype I] in
theorem smooth [IsAlgClosed K] {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]
    (B : X →ₗ[K] P3 K →ₗ[K] V K →ₗ[K] Y)
    (F : P3 K →ₗ[K] P3 K →ₗ[K] V K)
    (bn : b ≠ 0) (dim : finrank K ((sight B).flip b).ker = 2)
    (cap : ∀ u, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    (comm : ∀ w, F w ∈ jointSymmetrizer B)
    (sym : ∀ u v, F u v = F v u) (nz : F ≠ 0)
    (p : P3 K) (hp : sight B p b = 0) : F p = 0 := by
  have wide (u) (un : u ≠ 0) : finrank K (sight B u).ker ≤ 1 := by
    rw [sight_kernel];exact cap _ un
  have sw (w u v) : sight B u (F w v) = sight B v (F w u) :=
    LinearMap.ext fun z => comm w z u v
  exact symmetric (Z:=X →ₗ[K] Y) (sight B) F bn dim wide sw sym nz p hp

namespace Section
variable (G : Section a η f b J R)
include G

theorem nonzero : ∃ d : D3 a η J, d ≠ 0 := by
  let _ := Module.nontrivial_of_finrank_pos G.pos
  exact exists_ne 0

theorem not_zero [IsAlgClosed K] (d : D3 a η J) (dn : d ≠ 0) : pencil a η J d ≠ 0 :=
  fun h => dn (Small.pencil_faithful_six G.rect G.rd G.hr (G.size.le.trans (by decide))
    (h.trans (map_zero (pencil a η J)).symm))

theorem van [IsAlgClosed K] (d : D3 a η J) (dn : d ≠ 0) (p : P3 K)
    (hp : Row a η J p b = 0) : pencil a η J d p = 0 := by
  have comm (w : P3 K) : pencil a η J d w ∈ jointSymmetrizer (family a η J) :=
    joint a η J G.rd.core.hη (pencil_into a η J _ ⟨d,rfl⟩ w)
  exact smooth (X:=Z3 a η J) (Y:=coordinateHyperplane η)
    (family a η J) (pencil a η J d) G.bn G.dim G.high comm
    (pencil_sym a η J G.rd.core.hη _ ⟨d,rfl⟩) (G.not_zero d dn) p hp

theorem wide_row (p : P3 K) (pn : p ≠ 0) : finrank K (Row a η J p).ker ≤ 1 := by
  rw [Row,sight_kernel]
  exact G.high _ pn

theorem zero [IsAlgClosed K] (d : D3 a η J) (dn : d ≠ 0) (p : P3 K)
    (hp : Row a η J p b = 0) : raw a η J d p = 0 := by
  apply rowLinearEquiv.injective
  rw [map_zero]
  exact G.van d dn p hp

end Section

end
end Length39.FiveFour

#print axioms Length39.FiveFour.Section.zero

/-! Every row pair is symmetric against the projected response.
Consequently any dependent pair modulo a common blocked line
must vanish modulo that line. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

theorem respects (p : V K × V K) (hp : p ∈ rowPairs a η J u v) :
    Row a η J v p.1 = Row a η J u p.2 := by
  apply LinearMap.ext
  intro w
  have one (x) : word a η J x * w.val ∈ B0 a η :=
    mem_conductor.mp w.property _ ⟨x,rfl⟩
  let t : Pairs a η J u v :=
    ⟨(⟨_,one u⟩,⟨_,one v⟩),sub_eq_zero.mpr (mul_left_comm _ _ _)⟩
  have left : firstPair a η J u v t = second a η J w u := by
    apply a.beta_injective
    rw [beta_second]
    exact beta_read _ _ t.val.1
  have right : secondPair a η J u v t = second a η J w v := by
    apply a.beta_injective
    rw [beta_second]
    exact beta_read _ _ t.val.2
  apply Subtype.ext
  have e := hp t
  rw [left,right] at e
  exact e

namespace Section
variable (G : Section a η f b J R)
include G
theorem regular_mod (ind : Independent u v) (hu : Row a η J u b = 0)
    (hv : Row a η J v b = 0) :
    RegularMod (Submodule.span K {b}) (rowPairs a η J u v) := by
  intro p hp r s nz into
  let Q := Row a η J
  let h := r • u + s • v
  have eq : Q h = r • Q u + s • Q v := by rw [show h = r • u + s • v from rfl,map_add,map_smul,map_smul]
  have off : Q h b = 0 := by
    rw [eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      show Q u b = 0 from hu,show Q v b = 0 from hv,smul_zero,smul_zero,add_zero]
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show b ∈ (Q h).ker from off))
    (by rw [finrank_span_singleton G.bn];exact G.wide_row _ (ind.combo _ _ nz))
  have swap : Q v p.1 = Q u p.2 := respects p hp
  have z (x : P3 K) (hx : Q x b = 0) : Q x (r • p.1 + s • p.2) = 0 := by
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp into
    rw [← hd,map_smul,hx,smul_zero]
  rw [line]
  constructor
  · rw [LinearMap.mem_ker,eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,swap,
      ← map_smul,← map_smul,← map_add]
    exact z _ hu
  rw [LinearMap.mem_ker,eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,← swap,
    ← map_smul,← map_smul,← map_add]
  exact z _ hv

end Section

end
end Length39.FiveFour

#print axioms Length39.FiveFour.Section.regular_mod

/-! The punctured second conductor takes values in the fixed
three-space at both arguments. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

theorem two_count [Infinite K] (fr : Frame a η J R) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) = 5) (ind : Independent u v) :
    24 ≤ finrank K (A2 a η J u v) + finrank K (D2 a η J u v) := by
  obtain ⟨t,h⟩ := slice_exists a η J u v fr.h1 ind
  have ho : M3 a η J * B0 a η ≤ coordinateOrthogonal a.toCoefficients.gamma.range := by
    apply le_trans _ (a.restricted_product_le_orthogonal (coordinateHyperplane η))
    rw [mul_comm,mul_le_iff_le_conductor]
    exact (M_sub a η J).trans ((mul_le_iff_le_conductor _ _ _).mp (by rw [mul_comm]))
  have he := two_direction a.toCoefficients.gamma.range (B0 a η)
    (word a η J t) (word a η J u) (word a η J v) h.unit
    (by rw [slice_span a η J u v t h]; exact ho)
  have hb : finrank K (B0 a η) = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ fr.hη)
    rw [B0,a.finrank_betaInto,hf,Fintype.card_fin]
  rw [slice_span a η J u v t h,a.finrank_range_gamma,Fintype.card_fin,hb,hr] at he
  change 2 * (4*4) + 3 * 12 ≤ 39 + finrank K (A2 a η J u v) +
    finrank K (D2 a η J u v) + finrank K (Z3 a η J) at he
  omega

theorem row_mass [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (hz : finrank K (Z3 a η J) = 5)
    (ind : Independent u v) (cap : finrank K (A2 a η J u v) ≤ 16)
    (edge : finrank K (A2 a η J u v) = 16 → omitted a η J u v = ∅) :
    5 + (if (omitted a η J u v).ncard = 3 then 0 else 1) <
      finrank K (bothRows a η J u v).range := by
  obtain ⟨t,h⟩ := slice_exists a η J u v rd.core.h1 ind
  have few := Small.plane_missing rect rd hr _ (omitted_same a η J u v t h rd.core.h1)
  have low := two_count rd.core hr hz ind
  have loss := rows_ker a η J u v
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(D2 a η J u v))
    (V₂:=V K →ₗ[K] rowPairs a η J u v) (bothRows a η J u v)
  by_cases top : finrank K (A2 a η J u v) = 16
  · rw [edge top,Set.ncard_empty] at loss
    split <;> omega
  split <;> omega

namespace Section
variable [IsAlgClosed K] (G : Section a η f b J R)
include G
theorem puncture (ind : Independent u v) (hu : Row a η J u b = 0)
    (hv : Row a η J v b = 0) :
    let B := Submodule.span K {b}
    finrank K (A2 a η J u v) ≤ 16 ∧
      B.prod B ≤ rowPairs a η J u v := by
  obtain ⟨d,dn⟩ := G.nonzero
  obtain ⟨cap,edge⟩ := plane_cap _ _ _ d G.rect R f G.rd G.hr dn _ _ ind
    (G.zero _ dn _ hu) (G.zero _ dn _ hv)
  have size := row_mass G.rect G.rd G.hr G.size ind cap edge
  have inj := rows_inj J R G.rd.core.hR
  have xn : u ᵥ* J ≠ 0 := fun e => ind.nx (inj (e.trans J.vecMulLinear.map_zero.symm))
  have out : v ᵥ* J ∉ Submodule.span K {u ᵥ* J} := by
    intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    exact ind.out (Submodule.mem_span_singleton.mpr ⟨t,inj (by rw [map_smul];exact ht)⟩)
  exact ⟨cap,line_in_pair _ _ _ G.bn (G.regular_mod ind hu hv)
    xn out (image_sub _ _ _ _ _ G.rd.core.hη) size
    (simple_cap G.rect G.rd G.hr G.mx ind)⟩

end Section

end
end Length39.FiveFour

#print axioms Length39.FiveFour.Section.puncture

/-! The fixed nine-dimensional subspace of the second code.
On every incident plane, multiplication by the second argument
lands in the product by the first on at least eight dimensions. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

abbrev quietRows (a : Square K I) (η b : V K) :=
  ((vecMulBilin K K b).comp (betaRead a η)).ker
abbrev strip (a : Square K I) (η b : V K) :=
  (quietRows a η b).map (B0 a η).subtype

theorem strip_sub : strip a η b ≤ B0 a η := by
  rintro _ ⟨p,_,rfl⟩
  exact p.property

theorem strip_cap (hn : η ≠ 0) (bn : b ≠ 0) : finrank K (strip a η b) ≤ 9 := by
  rw [strip,Submodule.finrank_map_subtype_eq]
  let Z := quietRows a η b
  let F := (betaRead a η).domRestrict Z
  have inj : Function.Injective F := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact (beta_read a η x.val).symm.trans
      ((congrArg a.toCoefficients.beta e).trans (beta_read a η y.val))
  exact block_cap (K:=K) (Z:=Z) η hn F inj (fun z => read_into a η z.val)
    b bn (fun z => z.property)

abbrev times (a : Square K I) (η x : V K) : Module.End K (I → K) :=
  LinearMap.mulLeft K (words a η x)

abbrev step (a : Square K I) (η : V K) (B : Submodule K (I → K)) (x y : V K) :=
  (B.map (times a η x)).mkQ.comp ((times a η y).domRestrict B)

theorem section_step [IsAlgClosed K] {c : I → Kˣ} (G : Section (a.rescale c) η f b J R)
    (ind : Independent u v) (hu : Row (a.rescale c) η J u b = 0)
    (hv : Row (a.rescale c) η J v b = 0) :
    8 ≤ finrank K (step a η (strip a η b) (u ᵥ* J) (v ᵥ* J)).ker := by
  let a' := a.rescale c
  let P := Pairs a' η J u v
  let B := strip a η b
  let F := step a η B (u ᵥ* J) (v ᵥ* J)
  obtain ⟨cap,sub⟩ := G.puncture ind hu hv
  have size : 8 ≤ finrank K P := by
    have lo := pair_size (B0 a' η) (word a' η J u) (word a' η J v)
    change 2 * finrank K (B0 a' η) ≤ finrank K (A2 a' η J u v) + finrank K P at lo
    rw [b_dim _ _ G.rd.core.hη] at lo
    change finrank K (A2 a' η J u v) ≤ 16 at cap
    omega
  have left (p : P) : p.val.1.val ∈ B := by
    have e := sub (show ((0 : V K),b) ∈ (Submodule.span K {b}).prod (Submodule.span K {b}) from
      ⟨Submodule.zero_mem _,Submodule.mem_span_singleton_self _⟩) p
    rw [zero_vecMul] at e
    exact ⟨p.val.1,e.symm,rfl⟩
  have right (p : P) : p.val.2.val ∈ B := by
    have e := sub (show (b,(0 : V K)) ∈ (Submodule.span K {b}).prod (Submodule.span K {b}) from
      ⟨Submodule.mem_span_singleton_self _,Submodule.zero_mem _⟩) p
    rw [zero_vecMul] at e
    exact ⟨p.val.2,e,rfl⟩
  let D : P →ₗ[K] B :=
    ((B0 a' η).subtype.comp ((LinearMap.fst K (B0 a' η) (B0 a' η)).comp
      P.subtype)).codRestrict B left
  have inj : Function.Injective D := by
    intro p q e
    apply pair_inj a' η J u v R G.rd.core ind 1 0 (Or.inl one_ne_zero)
    rw [one_smul,zero_smul,add_zero]
    have h1 := congrArg (fun z : B => z.val) e
    have h2 : p.val.1 = q.val.1 := Subtype.ext h1
    exact congrArg (betaRead a' η) h2
  have inside : D.range ≤ F.ker := by
    rintro _ ⟨p,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨_,right p,?_⟩
    change words a η (u ᵥ* J) * p.val.2.val = words a η (v ᵥ* J) * p.val.1.val
    rw [← rescale_product a η c,← rescale_product a η c (v ᵥ* J)]
    have e := pair_left (B0 a' η) (word a' η J u) (word a' η J v) p
    change words a' η (v ᵥ* J) * p.val.1.val = words a' η (u ᵥ* J) * p.val.2.val at e
    funext i
    have eq := congrFun e i
    rw [Pi.mul_apply,Pi.mul_apply] at eq
    change words a' η (u ᵥ* J) i * ((c i).val * p.val.2.val i) =
      words a' η (v ᵥ* J) i * ((c i).val * p.val.1.val i)
    rw [mul_left_comm,mul_left_comm (words a' η (v ᵥ* J) i),eq]
  exact size.trans ((LinearMap.finrank_range_of_inj inj).ge.trans (Submodule.finrank_mono inside))

end
end Length39.FiveFour

#print axioms Length39.FiveFour.section_step

/-! Products by a three-dimensional argument space gain at
least two dimensions on every nonzero part of the second code. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

section
variable {D E A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

omit [Fintype I] in
theorem plus_two [IsAlgClosed K] (F : A →ₗ[K] D →ₗ[K] E)
    (hA : finrank K A = 3) (hD : 0 < finrank K D)
    (nz : ∀ x y, F x y = 0 → x = 0 ∨ y = 0) :
    finrank K D + 2 ≤ finrank K E := by
  let _ := Module.nontrivial_of_finrank_pos (show 0 < finrank K A by omega)
  obtain ⟨a,an⟩ := exists_ne (0 : A)
  have inj : Function.Injective (F a) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x h => (nz a x h).resolve_left an))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  by_contra! bad
  by_cases eq : finrank K D = finrank K E
  · let _ := Module.nontrivial_of_finrank_pos hD
    have b := finrank_right_le_one_of_nonsingular_bilinear eq F.flip
      (fun x y e => (nz y x e).symm)
    omega
  let B : (Fin (finrank K D) → K) ≃ₗ[K] D := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
  let G : A →ₗ[K] (Fin (finrank K D) → K) →ₗ[K] E :=
    { toFun := fun a => (F a).comp B.toLinearMap
      map_add' := by intro x y;rw [map_add,LinearMap.add_comp]
      map_smul' := by intro c x;rw [map_smul,LinearMap.smul_comp];rfl }
  let _ : NeZero (finrank K D) := ⟨hD.ne'⟩
  have m := High39.Pencil.bound (K:=K) (A:=A) (r:=finrank K D) (W:=E) (by omega) G
    (fun x y e => (nz x (B y) e).imp_right (fun h => B.injective (h.trans (map_zero B).symm)))
  omega
end

variable {H : Submodule K (V K)} {B : Submodule K (I → K)}

theorem grow [IsAlgClosed K] (prep : Prepared a η)
    (dH : finrank K H = 3) (sub : B ≤ B0 a η)
    (D : Submodule K B) (pos : 0 < finrank K D)
    (E : Submodule K (I → K)) (into : ∀ u ∈ H, ∀ z : D, words a η u * z.val.val ∈ E) :
    finrank K D + 2 ≤ finrank K E := by
  let F : H →ₗ[K] D →ₗ[K] E :=
    { toFun := fun u =>
        ((LinearMap.mulLeft K (words a η u.val)).comp (B.subtype.comp D.subtype)).codRestrict
          E (into _ u.property)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change words a η (u.val + v.val) * z.val.val =
          words a η u.val * z.val.val + words a η v.val * z.val.val
        rw [map_add,add_mul]
      map_smul' := by
        intro t u
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change words a η (t • u.val) * z.val.val = t • (words a η u.val * z.val.val)
        rw [map_smul,smul_mul_assoc] }
  refine plus_two (K:=K) (A:=H) (D:=D) (E:=E) F dH pos ?_
  intro x y e
  have h : words a η x.val * y.val.val = 0 := congrArg Subtype.val e
  rcases prep.hnz _ (words_mem _ _ _) _ (sub y.val.property) h with hx|hy
  · exact Or.inl (Subtype.ext (words_injective _ _ prep.hη (hx.trans (map_zero _).symm)))
  exact Or.inr (Subtype.ext (Subtype.ext hy))

end
end Length39.FiveFour

#print axioms Length39.FiveFour.grow

/-! Three suitably chosen incident planes would give a pencil
of rank at most one. Neither a common image line nor a common
hyperplane kernel is compatible with product growth. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

variable {H : Submodule K (V K)} {B : Submodule K (I → K)} {z : V K}

abbrev span3 (x y z : V K) := (Submodule.span K {x} ⊔ Submodule.span K {y}) ⊔ Submodule.span K {z}

theorem step_add (a : Square K I) (η : V K) (B : Submodule K (I → K))
    (x y z : V K) (t : K) (w : B) :
    step a η B x (y + t • z) w = step a η B x y w + t • step a η B x z w := by
  let Q := (B.map (times a η x)).mkQ
  change Q (words a η (y + t • z) * w.val) =
    Q (words a η y * w.val) + t • Q (words a η z * w.val)
  rw [map_add,map_smul,add_mul,smul_mul_assoc,map_add,map_smul]

theorem cost [IsAlgClosed K] (prep : Prepared a η) (dH : finrank K H = 3)
    (eq : span3 x y z = H) (sub : B ≤ B0 a η)
    (D : Submodule K B) (pos : 0 < finrank K D)
    (L : Submodule K ((I → K) ⧸ (B.map (times a η x))))
    (sy : ∀ w ∈ D, step a η B x y w ∈ L)
    (sz : ∀ w ∈ D, step a η B x z w ∈ L) :
    finrank K D + 2 ≤ finrank K B + finrank K L := by
  let X := B.map (times a η x)
  let E := L.comap X.mkQ
  have top : finrank K E ≤ finrank K B + finrank K L := by
    have le : E.map X.mkQ ≤ L := by rintro _ ⟨w,hw,rfl⟩;exact hw
    have into : (E ⊓ X.mkQ.ker : Submodule K (I → K)) ≤ X := by
      rw [Submodule.ker_mkQ];exact inf_le_right
    have hi := (Submodule.finrank_mono into).trans (Submodule.finrank_map_le _ _)
    have lo := Submodule.finrank_mono le
    have d := count_kernel X.mkQ E
    exact (show ∀ a b c d e : ℕ, a ≤ b → c ≤ d → c+a=e → e ≤ b+d by intros;omega)
      _ _ _ _ _ hi lo d
  refine le_trans (grow prep dH sub D pos E ?_) top
  intro u hu w
  let T := ((LinearMap.mulRight K w.val.val).comp (words a η))
  have cover : H ≤ E.comap T := by
    rw [← eq]
    apply sup_le _ ((Submodule.span_singleton_le_iff_mem z (E.comap T)).mpr (sz _ w.property))
    apply sup_le _ ((Submodule.span_singleton_le_iff_mem y (E.comap T)).mpr (sy _ w.property))
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change X.mkQ (words a η x * w.val.val) ∈ L
    rw [show X.mkQ (words a η x * w.val.val) = 0 from
      (Submodule.Quotient.mk_eq_zero X).mpr ⟨_,w.val.property,rfl⟩]
    exact L.zero_mem
  exact cover hu

theorem impossible_pencil [IsAlgClosed K] (prep : Prepared a η) (dH : finrank K H = 3)
    (eq : span3 x y z = H) (sub : B ≤ B0 a η) (size : finrank K B ≤ 9)
    {t : K} (tn : t ≠ 0)
    (dy : 8 ≤ finrank K (step a η B x y).ker)
    (dz : 8 ≤ finrank K (step a η B x z).ker)
    (dw : 8 ≤ finrank K (step a η B x (y + t • z)).ker) : False := by
  let Y := step a η B x y
  let Z := step a η B x z
  let W := step a η B x (y + t • z)
  have rz : finrank K Z.range ≤ 1 := by
    have e := Z.finrank_range_add_finrank_ker
    change 8 ≤ finrank K Z.ker at dz
    omega
  have rw' : finrank K W.range ≤ 1 := by
    have e := W.finrank_range_add_finrank_ker
    change 8 ≤ finrank K W.ker at dw
    omega
  have all (w : B) : W w = Y w + t • Z w := step_add _ _ _ _ _ _ _ _
  change 8 ≤ finrank K Y.ker at dy
  by_cases inc : Y.ker ≤ Z.ker
  · have d := cost prep dH eq sub Y.ker (by omega) ⊥
      (fun w hw => LinearMap.mem_ker.mp hw) (fun w hw => LinearMap.mem_ker.mp (inc hw))
    rw [finrank_bot] at d
    omega
  obtain ⟨w,hw,wn⟩ := Set.not_subset.mp inc
  have nz : Z w ≠ 0 := wn
  have mem : Z w ∈ W.range := by
    apply (Submodule.smul_mem_iff _ tn).mp
    exact ⟨w,by rw [all,LinearMap.mem_ker.mp hw,zero_add]⟩
  have inW : Z.range ≤ W.range :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show Z w ∈ Z.range from ⟨w,rfl⟩))
      (rz.trans_eq (finrank_span_singleton nz).symm)).ge.trans
      ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
  have inY (v : B) : Y v ∈ W.range := by
    have e := W.range.sub_mem (show W v ∈ W.range from ⟨v,rfl⟩)
      (W.range.smul_mem t (inW (show Z v ∈ Z.range from ⟨v,rfl⟩)))
    rwa [all,add_sub_cancel_right] at e
  have pos := dy.trans Y.ker.finrank_le
  have d := cost prep dH eq sub ⊤ (by rw [finrank_top];omega) W.range
    (fun v _ => inY v) (fun v _ => inW ⟨v,rfl⟩)
  rw [finrank_top] at d
  omega

end
end Length39.FiveFour

#print axioms Length39.FiveFour.impossible_pencil

/-! Through a point of a generic plane, choose two more planes
of the same open family. Their three quotient maps cannot all
have hyperplane kernels. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

variable {H : Submodule K (V K)} {B : Submodule K (I → K)}

theorem no_incidence [IsAlgClosed K] (prep : Prepared a η)
    (dH : finrank K H = 3) (sub : B ≤ B0 a η) (size : finrank K B ≤ 9)
    (op : OpenLine K T) (ne : T.Nonempty)
    (prop : ∀ f ∈ T, ¬H ≤ coordinateHyperplane f)
    (all : ∀ f ∈ T, ∀ x ∈ H, ∀ y ∈ H, x ≠ 0 → y ∉ Submodule.span K {x} →
      f ⬝ᵥ x = 0 → f ⬝ᵥ y = 0 → 8 ≤ finrank K (step a η B x y).ker) : False := by
  obtain ⟨f,hf⟩ := ne
  obtain ⟨p,hp,pn⟩ := Set.not_subset.mp (prop f hf)
  have fp : f ⬝ᵥ p ≠ 0 := pn
  have fn : f ≠ 0 := fun h => fp (by rw [h,zero_dotProduct])
  have d : 2 ≤ finrank K ↥(H ⊓ coordinateHyperplane f : Submodule K (V K)) := by
    have lo := Submodule.finrank_sup_add_finrank_inf_eq H (coordinateHyperplane f)
    have hi := (H ⊔ coordinateHyperplane f).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at hi
    exact (show ∀ a b c d : ℕ, a+b=c+d → a≤4 → c=3 → d+1=4 → 2 ≤ b by intros;omega)
      _ _ _ _ lo hi dH (hyper_dim f fn)
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ d
  have fx : f ⬝ᵥ x = 0 := hx.2
  have fy : f ⬝ᵥ y = 0 := hy.2
  obtain ⟨l,ly,lx⟩ := unit_separate y x out
  obtain ⟨u,hu⟩ := ((op f hf l).insert 0).exists_notMem
  let g := f + u • l
  have hg : g ∈ T := by_contra fun h => hu (Or.inr h)
  have gx : g ⬝ᵥ x = 0 := by
    unfold g
    rw [add_dotProduct,smul_dotProduct,fx,lx,smul_zero,add_zero]
  have gy : g ⬝ᵥ y ≠ 0 := by
    unfold g
    rw [add_dotProduct,smul_dotProduct,fy,ly,smul_eq_mul,mul_one,zero_add]
    exact fun h => hu (Or.inl h)
  let z := p - ((g ⬝ᵥ p) / (g ⬝ᵥ y)) • y
  have hz : z ∈ H := H.sub_mem hp (H.smul_mem _ hy.1)
  have fz : f ⬝ᵥ z ≠ 0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul,fy,smul_zero,sub_zero]
    exact fp
  have gz : g ⬝ᵥ z = 0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ gy,sub_self]
  have no : z ∉ Submodule.span K {x} ⊔ Submodule.span K {y} := by
    have sub : (Submodule.span K {x} ⊔ Submodule.span K {y}) ≤ coordinateHyperplane f :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.2)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hy.2)
    exact fun h => fz (sub h)
  have span : span3 x y z = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.1)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hy.1))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    rw [span3,Submodule.finrank_sup_span_singleton no,
      Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn,dH]
  obtain ⟨k,hk⟩ := ((op f hf g).insert 0).exists_notMem
  have kn : k ≠ 0 := fun e => hk (Or.inl e)
  let t := -(k * (g ⬝ᵥ y)) / (f ⬝ᵥ z)
  have tn : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero kn gy)) fz
  have zo : z ∉ Submodule.span K {x} := fun e => no (Submodule.mem_sup_left e)
  have hit : f + k • g ∈ T := by_contra fun h => hk (Or.inr h)
  refine impossible_pencil prep dH span sub size tn
    (all f hf x hx.1 y hy.1 xn out fx fy)
    (all g hg x hx.1 z hz xn zo gx gz)
    (all _ hit x hx.1 _ (H.add_mem hy.1 (H.smul_mem t hz)) xn ?_ ?_ ?_)
  · intro e
    have m : y + t • z ∈ coordinateHyperplane f :=
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.2) e
    change f ⬝ᵥ (y + t • z) = 0 at m
    rw [dotProduct_add,dotProduct_smul,fy,zero_add,smul_eq_mul] at m
    exact mul_ne_zero tn fz m
  · rw [add_dotProduct,smul_dotProduct,fx,gx,smul_zero,add_zero]
  unfold t
  rw [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
    dotProduct_smul,fy,gz,zero_add,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,
    div_mul_cancel₀ _ fz,neg_add_cancel]

end
end Length39.FiveFour

#print axioms Length39.FiveFour.no_incidence

/-! Fixed blocked hyperplanes are impossible when the projected
second conductor has dimension five and the full dual has
dimension at most twenty-five. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

variable {H : Submodule K (V K)} {c : I → Kˣ}

def BlockedChart (a : Square K I) (η f b : V K) (H : Submodule K (V K))
    (c : I → Kˣ) (J : Chart K) (R : Test K) : Prop :=
  Ready (a.rescale c) η J R f ∧ HighRows (a.rescale c) η J ∧
  (∀ u, u ᵥ* J ∈ H → b ∈ blocked (family (a.rescale c) η J) u) ∧
  (∃ u, b ∉ blocked (family (a.rescale c) η J) u)

namespace BlockedChart
variable (G : BlockedChart a η f b H c J R)
include G

theorem proper (fn : f ≠ 0) (dh : finrank K H = 3) :
    ¬ H ≤ coordinateHyperplane f := by
  intro le
  have eq := Submodule.eq_of_le_of_finrank_le le
    (by rw [dh];exact (Nat.add_right_cancel (hyper_dim f fn) : finrank K (coordinateHyperplane f) = 3).le)
  obtain ⟨u,bad⟩ := G.2.2.2
  apply bad
  apply G.2.2.1
  rw [eq,← chart_image f fn J R G.1.core.hR G.1.hf]
  exact ⟨u,rfl⟩

theorem plane_step [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (pos : 0 < finrank K (D3 (a.rescale c) η J)) (hf : f ∈ S) (bn : b ≠ 0)
    (hx : x ∈ H) (hy : y ∈ H) (xn : x ≠ 0) (out : y ∉ Submodule.span K {x})
    (fx : f ⬝ᵥ x = 0) (fy : f ⬝ᵥ y = 0) :
    8 ≤ finrank K (step a η (strip a η b) x y).ker := by
  obtain ⟨rd,high,kill,q,bad⟩ := G
  have fn := (A.win.center _ hf).1
  have eq := chart_image f fn J R rd.core.hR rd.hf
  obtain ⟨u,rfl⟩ := eq.ge (show x ∈ coordinateHyperplane f from fx)
  obtain ⟨v,rfl⟩ := eq.ge (show y ∈ coordinateHyperplane f from fy)
  have ind : Independent u v := by
    constructor
    · exact fun h => xn (by rw [h,map_zero])
    intro h
    obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp h
    exact out (Submodule.mem_span_singleton.mpr ⟨s,by rw [← map_smul,e]⟩)
  let L := ((Row (a.rescale c) η J).flip b).ker
  have hu := (row_zero _).mpr (kill _ hx)
  have hv := (row_zero _).mpr (kill _ hy)
  have dim : finrank K L = 2 := by
    have lower := Submodule.finrank_mono (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show u ∈ L from hu))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show v ∈ L from hv)))
    rw [Submodule.finrank_sup_span_singleton ind.out,finrank_span_singleton ind.nx] at lower
    have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
      (show L ≠ ⊤ from fun e => bad ((row_zero q).mp (show q ∈ L from e.ge Submodule.mem_top))))
    rw [finrank_top,show finrank K (P3 K) = 3 by simp [P3]] at upper
    exact le_antisymm (Nat.le_of_lt_succ upper) lower
  have site : Section (a.rescale c) η f b J R := by
    exact ⟨rect,rd,A.size,max_rescale _ _ A.max c,pos,
      (projected_dimension _ _ _ _ _ _ rd fn).trans (A.win.dim f hf),high,bn,dim⟩
  exact section_step site ind hu hv

end BlockedChart
end
end Length39.FiveFour

namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open FiveFour
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem no_five_blocked_positive [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S)
    (H : Submodule K (V K)) (dh : finrank K H = 3) (b : V K) (bn : b ≠ 0)
    (good : ∀ f ∈ T, ∃ (c : I → Kˣ) (J : Chart K) (R : Test K),
      Ready (a.rescale c) η J R f ∧ 0 < finrank K (D3 (a.rescale c) η J) ∧
      HighRows (a.rescale c) η J ∧
      (∀ u, u ᵥ* J ∈ H → b ∈ blocked (family (a.rescale c) η J) u) ∧
      (∃ u, b ∉ blocked (family (a.rescale c) η J) u)) : False := by
  apply no_incidence A.win.prep dh (strip_sub (b:=b)) (strip_cap A.win.prep.hη bn) op ne
  · intro f hf
    obtain ⟨c,J,R,rd,_,h⟩ := good _ hf
    exact BlockedChart.proper (show BlockedChart a η f b H c J R from ⟨rd,h⟩)
      (A.win.center _ (sub hf)).1 dh
  intro f hf x hx y hy xn out fx fy
  obtain ⟨c,J,R,rd,pos,h⟩ := good _ hf
  exact BlockedChart.plane_step (show BlockedChart a η f b H c J R from ⟨rd,h⟩)
    A rect pos (sub hf) bn hx hy xn out fx fy

theorem no_five_blocked [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (low : finrank K (dualTest a η).range ≤ 25)
    (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S)
    (H : Submodule K (V K)) (dh : finrank K H = 3) (b : V K) (bn : b ≠ 0)
    (good : ∀ f ∈ T, ∃ (c : I → Kˣ) (J : Chart K) (R : Test K),
      Ready (a.rescale c) η J R f ∧ HighRows (a.rescale c) η J ∧
      (∀ u, u ᵥ* J ∈ H → b ∈ blocked (family (a.rescale c) η J) u) ∧
      (∃ u, b ∉ blocked (family (a.rescale c) η J) u)) : False := by
  apply no_five_blocked_positive A rect T op ne sub H dh b bn
  intro f hf
  obtain ⟨c,J,R,rd,h⟩ := good _ hf
  refine ⟨c,J,R,rd,?_,h⟩
  by_contra! bad
  have e := DualGrowth.dual_twenty_six rd A.size (Nat.eq_zero_of_le_zero bad)
  rw [High39.Last.same_dual] at e
  exact (by decide : ¬(26:ℕ) ≤ 25) (e.trans low)

end Length39
#print axioms Length39.no_five_blocked_positive
#print axioms Length39.no_five_blocked
