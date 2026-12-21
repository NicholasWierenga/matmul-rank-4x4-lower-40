module

public import Generator344
public import SixSimple344

@[expose] public section

/-! A missing rank-one test supplies generators separating the two
dual directions annihilating the image at the drop. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)
    (five : finrank K (planeValues a η) = 5)
include hr n z safe five

theorem dropped_test {u : Three K} {b : V K} (un : u ≠ 0) (bn : b ≠ 0)
    (e : normalizedRead a η u b = 0) :
    ∃ p : Three K, p ≠ 0 ∧ p ⬝ᵥ u = 0 ∧
      vecMulVec p b ∈ a.toCoefficients.supportedTests (missing a η u) := by
  let J := missing a η u
  have d : Five.Drop (normalizedRead a η) u := ⟨un,b,bn,e⟩
  have low := (gap_drop hr n z safe five d).1
  obtain ⟨C,hC,cn⟩ := (a.toCoefficients.supportedTests J).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp low.ge)
  have cap : finrank K (response a η u).ker ≤ 1 := by
    rw [response_kernel]
    have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
    exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
      (show finrank K (V K) = 4 by simp [V]) hf z u un
  have eq : Submodule.span K {b} = (response a η u).ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (LinearMap.mem_ker.mpr (congrArg Subtype.val e))
    rw [finrank_span_singleton bn]
    exact cap
  have rows : C ∈ matricesInto (S:=Fin 3) (Submodule.span K {b}) := by
    rw [eq]
    apply (mem_matricesInto _ _).mpr
    apply le_trans _ (off_rows a η u J (fun _ hi => hi))
    exact le_iSup (fun D : a.toCoefficients.supportedTests J =>
      D.val.vecMulLinear.range) ⟨C,hC⟩
  obtain ⟨p,hp⟩ := (transpose_mem_matricesInto_span_iff b C.transpose).mp
    (by rwa [transpose_transpose])
  have pe : vecMulVec p b = C := by
    ext i j
    have r : b j * p i = C i j := congrArg (fun D : Matrix (Fin 4) (Fin 3) K => D j i) hp
    exact (mul_comm _ _).trans r
  have pn : p ≠ 0 := fun zero => cn (by rw [← pe,zero];simp)
  rw [← pe] at hC
  have hu := a.fixedColumnSpace_le_span_of_gamma_supported J p b bn
    ((Coefficients.mem_supportedTests _ _ _).mp hC)
  have core : p ∈ matrixColumnCore (Submodule.span K (a.U '' J)) := fun q => hu ⟨q,rfl⟩
  have h : u ⬝ᵥ p = 0 := off_core a η u J (fun _ hi => hi) n.nonzero core
  exact ⟨p,pn,(dotProduct_comm _ _).trans h,hC⟩

theorem drop_span {u : Three K} {b : V K} (un : u ≠ 0) (bn : b ≠ 0)
    (e : normalizedRead a η u b = 0) :
    Five.hyper u ≤ (Five.fiber (normalizedRead a η) u).map
      (Five.mark (normalizedRead a η) b) := by
  obtain ⟨p,pn,pu,hC⟩ := dropped_test hr n z safe five un bn e
  let C := vecMulVec p b
  let G := support a C
  have miss (i : I) (hi : i ∈ G) : rectWord a η u i = 0 :=
    support_le a (missing a η u) C hC hi
  have cn : C ≠ 0 := fun h => ((outerProduct_eq_zero_iff p b).mp h).elim pn bn
  have Cmem : C ∈ a.toCoefficients.supportedTests G :=
    (Coefficients.mem_supportedTests _ _ _).mpr (fun _ h => not_not.mp h)
  have eq := missing_plane a η hr n z u un G miss
    ((a.toCoefficients.supportedTests G).ne_bot_iff.mpr ⟨C,Cmem,cn⟩)
  let J : Three K →ₗ[K] Five.Form K := (dotProductBilin K K).flip
  have le : Five.hyper u ≤ (firstPoints a η G).map J := by
    rw [eq]
    intro f hf
    obtain ⟨t,ht⟩ := (dotProductEquiv K (Fin 3)).surjective f
    have et : J t = f := LinearMap.ext fun v =>
      (dotProduct_comm v t).trans (DFunLike.congr_fun ht _)
    refine ⟨t,?_,et⟩
    exact (DFunLike.congr_fun et u).trans (Five.mem_hyper.mp hf)
  apply le.trans
  rw [firstPoints,Submodule.map_le_iff_le_comap,Submodule.map_le_iff_le_comap,Submodule.span_le]
  rintro _ ⟨i,hi,rfl⟩
  change labelForm a η i ∈ (Five.fiber (normalizedRead a η) u).map (Five.mark (normalizedRead a η) b)
  have val : labelForm a η i u = 0 := (label_eval _ _ _ _).trans (miss i hi)
  obtain ⟨R,s,read⟩ := (gap_drop hr n z safe five
    (show Five.Drop (normalizedRead a η) u from ⟨un,b,bn,e⟩)).2 i (miss i hi)
  have zero : s b = 0 := by
    have h := read u b
    rw [val,e,map_zero,zero_smul,zero_add] at h
    exact (smul_eq_zero.mp h.symm).resolve_right un
  let k := dotProductBilin K K p
  have mem : k.comp R ∈ Five.fiber (normalizedRead a η) u := by
    apply Five.fiber_iff.mpr
    intro x
    have h := congrArg k (read u x)
    rw [val,zero_smul,map_zero,map_add,map_smul,show k u = 0 from pu,smul_zero,add_zero] at h
    exact h.symm
  apply (Submodule.smul_mem_iff _ (show a.toCoefficients.gamma C i ≠ 0 from hi)).mp
  refine ⟨_,mem,?_⟩
  apply LinearMap.ext
  intro v
  have h := congrArg k (read v b)
  rw [zero,zero_smul,add_zero,map_smul,smul_eq_mul,mul_comm] at h
  unfold C
  rw [gamma_at]
  exact h.symm

end
end Rect33

#print axioms Rect33.drop_span

