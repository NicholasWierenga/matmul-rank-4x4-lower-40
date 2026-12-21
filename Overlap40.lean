module

public import Incident40
public import LowFreedom40

@[expose] public section

/-! Differentiate the second chart while keeping its normal fixed.
A row in the kernel of the projection to the first chart would yield
two copies of the same nonzero vector in the common restriction. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable [CharZero K]
variable {d : I → Kˣ} {g : V K} {L : Chart K} {T : Test K} {δ : Diff K}

def Slide (a : Square K I) (η f g : V K) : Prop :=
  ∀ z : V K, ∃ δ : Diff K, (∀ x ∈ constSet a η, δ x = 0) ∧ δ ∘ f = z ∧ δ ∘ g = 0

theorem slide (u : FreeOver (constSet a η) f) (v : FreeOver (constSet a η ∪ Set.range f) g) :
    Slide a η f g := by
  intro z
  obtain ⟨δ,h,p,q⟩ := u.pair v z 0
  exact ⟨δ,h,funext p,funext q⟩

theorem diff_vec (δ : Diff K) (x s : V K) :
    Three.tangent δ (vecMulVec x s) = vecMulVec (δ ∘ x) s + vecMulVec x (δ ∘ s) := by
  ext i j
  simp [Three.tangent,vecMulVec,Derivation.leibniz,mul_comm,add_comm]

theorem diff_sub (δ : Diff K) (X Y : M4 K) :
    Three.tangent δ (X-Y) = Three.tangent δ X - Three.tangent δ Y := by
  ext i j
  simp [Three.tangent]

theorem reverse_transverse (G : Low (a.rescale c) η J R f)
    (H : Low (a.rescale d) η L T g) (inc : Incident a η f J (J *ᵥ g)) (move : Slide a η f g) :
    sheet a η g ⊓ fibres f = ⊥ := by
  apply bot_unique
  rintro X ⟨m,t⟩
  obtain ⟨s,rfl⟩ := mem_fibres.mp t
  suffices s = 0 by
    rw [this]
    exact show vecMulVec f (0 : V K) = 0 by ext;simp [vecMulVec]
  apply no_fibre G inc
  intro v
  obtain ⟨δ,h,hf,hg⟩ := move (R *ᵥ v)
  have k := preserve h hg (show vecMulVec f s ∈ sheet a η g from m)
  have b := inclusion G H inc (Submodule.mem_map_of_mem (f:=left J) k)
  change J * Three.tangent δ (vecMulVec f s) ∈
    projected (a.rescale c) η J ⊔ fibres (J *ᵥ g) at b
  rwa [diff_vec,hf,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,mulVec_mulVec,
    G.rd.core.hR,one_mulVec,G.rd.hf,zero_vecMulVec,add_zero] at b

theorem match_sheet (G : Low (a.rescale c) η J R f)
    (H : Low (a.rescale d) η L T g) (inc : Incident a η f J (J *ᵥ g)) (move : Slide a η f g) :
    (sheet a η g).map (left J) = projected (a.rescale c) η J ⊔ fibres (J *ᵥ g) := by
  have dim := count_kernel (left J) (sheet a η g)
  rw [ker_left G.ker,reverse_transverse G H inc move,finrank_bot,add_zero,dim_sheet H] at dim
  apply Submodule.eq_of_le_of_finrank_le (inclusion G H inc)
  rw [dim]
  have size := Submodule.finrank_sup_add_finrank_inf_eq
    (projected (a.rescale c) η J) (fibres (J *ᵥ g))
  rw [G.five, dim_fibres inc.1] at size
  exact (Nat.le_add_right _ _).trans size.le

theorem match_lift (G : Low (a.rescale c) η J R f)
    (H : Low (a.rescale d) η L T g) (inc : Incident a η f J (J *ᵥ g)) (move : Slide a η f g)
    {X : M4 K} (m : X ∈ sheet a η f) : ∃ s, X - vecMulVec f s ∈ sheet a η g := by
  have e : left J X ∈ (sheet a η g).map (left J) := by
    rw [match_sheet G H inc move]
    rw [sheet_eq G] at m
    exact Submodule.mem_sup_left m
  obtain ⟨Y,hY,y⟩ := e
  have k : X - Y ∈ fibres f := by
    rw [← ker_left G.ker,LinearMap.mem_ker,map_sub,y,sub_self]
  obtain ⟨s,hs⟩ := mem_fibres.mp k
  exact ⟨s,by rw [hs,sub_sub_cancel];exact hY⟩

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.match_lift

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable [CharZero K]
variable {d : I → Kˣ} {g : V K} {L : Chart K} {T : Test K} {δ : Diff K}

def Nearby (a : Square K I) (η f : V K) (J : Chart K) (g : V K) : Prop :=
  Incident a η f J (J *ᵥ g) ∧ Slide a η f g ∧ ∃ d L T, Low (a.rescale d) η L T g

theorem nearby_on [IsAlgClosed K] (G : Low (a.rescale c) η J R f)
    (rect : RectBound K 3 33) (dense : FreeLow a η S) (free : FreeOver (constSet a η) f)
    (U : Set (V K)) (ou : OpenLine K U) (nu : U.Nonempty)
    (W : Set (P3 K)) (ow : OpenLine K W) (nw : W.Nonempty) :
    ∃ g ∈ S ∩ U, J *ᵥ g ∈ W ∧ Nearby a η f J g := by
  obtain ⟨Z,oz,nz,ok⟩ := incident_open G rect
  obtain ⟨u,hu⟩ := meet oz ow nz nw
  have eq : J.mulVecLin (R *ᵥ u) = u := by
    rw [mulVecLin_apply,mulVec_mulVec,G.rd.core.hR,one_mulVec]
  have n : (J.mulVecLin ⁻¹' (Z ∩ W)).Nonempty := ⟨R *ᵥ u,Set.mem_preimage.mpr (eq.symm ▸ hu)⟩
  have op := (oz.inter ow).preimage J.mulVecLin
  obtain ⟨g,⟨hg,m,b⟩,fg,l⟩ := dense (constSet a η ∪ Set.range f)
    ((const_finite _ _).union (Set.finite_range _)) _ (ou.inter op) (meet ou op nu n)
  exact ⟨g,⟨hg,m⟩,b.2,ok _ b.1,slide free fg,l⟩

def fixedDiff (C : Set K) : Submodule K (Diff K) where
  carrier := {δ | ∀ c ∈ C, δ c = 0}
  zero_mem' := by intro c _;rfl
  add_mem' := by intro x y hx hy c hc; simp [hx c hc,hy c hc]
  smul_mem' := by intro r x hx c hc; simp [hx c hc]

def readDiff (x : V K) : Diff K →ₗ[K] V K where
  toFun δ := δ ∘ x
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def matrixDiff (X : M4 K) : Diff K →ₗ[K] M4 K where
  toFun δ := Three.tangent δ X
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem chooseDiff (free : FreeOver (constSet a η) f) (R : Test K) :
    ∃ F : P3 K →ₗ[K] Diff K, ∀ u,
      (∀ x ∈ constSet a η, F u x = 0) ∧ F u ∘ f = R *ᵥ u := by
  let W := fixedDiff (constSet a η)
  let E := (readDiff f).domRestrict W
  have onto : Function.Surjective E := by
    intro v
    obtain ⟨δ,h,e⟩ := free v
    exact ⟨⟨δ,h⟩,funext e⟩
  obtain ⟨M,hM⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  exact ⟨W.subtype.comp (M.comp R.mulVecLin),fun u => ⟨(M _).property,DFunLike.congr_fun hM (R *ᵥ u)⟩⟩

theorem derivative_match (G : Low (a.rescale c) η J R f)
    (H : Low (a.rescale d) η L T g) (inc : Incident a η f J (J *ᵥ g)) (move : Slide a η f g)
    {X : M4 K} (m : X ∈ sheet a η f) {s : V K} (l : X - vecMulVec f s ∈ sheet a η g)
    (F : P3 K →ₗ[K] Diff K) (fixed : ∀ u, (∀ x ∈ constSet a η, F u x = 0) ∧ F u ∘ f = R *ᵥ u)
    (u : P3 K) :
    left J (Three.tangent (F u) X) - vecMulVec u s ∈
      projected (a.rescale c) η J ⊔ fibres (J *ᵥ g) := by
  obtain ⟨δ,h,hf,hg⟩ := move (R *ᵥ u)
  have k := inclusion G H inc (Submodule.mem_map_of_mem (f:=left J) (preserve h hg l))
  change J * Three.tangent δ (X - vecMulVec f s) ∈
      projected (a.rescale c) η J ⊔ fibres (J *ᵥ g) at k
  rw [diff_sub,diff_vec,hf,Matrix.mul_sub,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,
    mulVec_mulVec,G.rd.core.hR,one_mulVec,G.rd.hf,zero_vecMulVec,add_zero] at k
  have zero : ∀ x ∈ constSet a η, (F u - δ) x = 0 :=
    fun x hx => sub_eq_zero.mpr (((fixed u).1 x hx).trans (h _ hx).symm)
  have eq : (F u - δ) ∘ f = 0 := by
    change F u ∘ f - δ ∘ f = 0
    rw [hf,(fixed u).2,sub_self]
  have b := preserve zero eq m
  rw [sheet_eq G] at b
  change left J (matrixDiff X (F u - δ)) ∈ projected (a.rescale c) η J at b
  rw [map_sub,map_sub] at b
  have z := Submodule.add_mem _ (Submodule.mem_sup_left b) k
  change left J (Three.tangent (F u) X) - left J (Three.tangent δ X) +
    (left J (Three.tangent δ X) - vecMulVec u s) ∈
      projected (a.rescale c) η J ⊔ fibres (J *ᵥ g) at z
  rwa [sub_add_sub_cancel] at z

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.derivative_match
