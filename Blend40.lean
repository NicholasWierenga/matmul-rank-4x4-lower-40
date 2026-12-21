module

public import PairGuard40

@[expose] public section

/-! Five copies of the two-column input. The first four copies
are detected by the four output rows. The remaining copy is
detected by a guarding word. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


abbrev Trial (K : Type*) := V K × V K
abbrev Many (X : Type*) := Fin 5 → X
abbrev Word (K I : Type*) := I → K
abbrev Ambient (K I : Type*) := Word K I × Many (Word K I)

omit [Fintype I] in
def repeatMap {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (F : X →ₗ[K] Y) : Many X →ₗ[K] Many Y :=
  LinearMap.pi fun i => F.comp (LinearMap.proj i)

def blend (b : Many (Word K I)) : Many (Word K I) →ₗ[K] Word K I :=
  ∑ j, (LinearMap.mulRight K (b j)).comp (LinearMap.proj j)

omit [Fintype I] in
theorem blend_apply (b w : Many (Word K I)) :
    blend b w = ∑ j, w j * b j := by
  rw [blend,LinearMap.sum_apply]
  rfl

def input (a : Square K I) (η θ : V K) :=
  repeatMap (pairSource a η θ)

def pack (a : Square K I) (η θ : V K) (b : Many (Word K I)) (y : I → K) :
    Many (Trial K) →ₗ[K] Ambient K I :=
  ((blend b).comp (input a η θ)).prod
    ((repeatMap (LinearMap.mulRight K y)).comp (input a η θ))

theorem source_formula (a : Square K I) (η θ : V K) (x : Trial K) :
    pairSource a η θ x =
      a.toCoefficients.alpha (vecMulVec η x.1 + vecMulVec θ x.2) := by
  rw [map_add]
  rfl

theorem source_inj (a : Square K I) (hn : η ≠ 0) (out : θ ∉ Submodule.span K {η}) :
    Function.Injective (pairSource a η θ) := by
  obtain ⟨x,hx,xe⟩ := unit_separate θ η out
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ h
  rw [source_formula] at h
  have eq : vecMulVec η u + vecMulVec θ v = 0 := a.alpha_injective (h.trans (map_zero _).symm)
  have zero := congrArg (fun B => x ᵥ* B) eq
  simp only [vecMul_add,vecMul_vecMulVec,hx,xe,one_smul,zero_smul,zero_add,vecMul_zero] at zero
  rw [zero,vecMulVec_zero,add_zero] at eq
  exact Prod.ext (((outerProduct_eq_zero_iff _ _).mp eq).resolve_left hn) zero

theorem mix_formula (a : Square K I) (η θ : V K) (B : M4 K)
    (he : B *ᵥ η = 0) (x : Trial K) :
    gammaOut a (pairSource a η θ x * a.toCoefficients.beta B) = vecMulVec (B *ᵥ θ) x.2 := by
  rw [source_formula,gammaOut_mul,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,he,
    zero_vecMulVec,zero_add]

theorem pair_base {B : M4 K} (hB : B ∈ matricesInto (S:=Fin 4) (pairRows η θ)) :
    B *ᵥ η = 0 ∧ B *ᵥ θ = 0 := by
  constructor
  · apply base_zero
    apply (mem_matricesInto _ _).mpr
    exact fun _ hx => ((mem_matricesInto _ _).mp hB hx).1
  apply base_zero
  apply (mem_matricesInto _ _).mpr
  exact fun _ hx => ((mem_matricesInto _ _).mp hB hx).2

theorem Scene.pack_injective [Infinite K] (A : Scene a η)
    (out : θ ∉ Submodule.span K {η}) (mem : y ∈ B0 a η) (yn : y ≠ 0) :
    ∃ b : Many (Word K I), Function.Injective (pack a η θ b y) := by
  obtain ⟨_,⟨C,hC,rfl⟩,det⟩ := A.guard out
  obtain ⟨p,hp,pe⟩ := unit_separate θ η out
  let B : Many (M4 K) := Fin.cons C (fun i => vecMulVec (Pi.single i 1) p)
  have he (j : Fin 5) : B j *ᵥ η = 0 := by
    refine Fin.cases (pair_base hC).1 ?_ j
    intro i
    change vecMulVec (Pi.single i 1) p *ᵥ η = 0
    rw [vecMulVec_mulVec,pe,op_smul_eq_smul,zero_smul]
  have ht (i : Fin 4) : B i.succ *ᵥ θ = Pi.single i 1 := by
    change vecMulVec (Pi.single i 1) p *ᵥ θ = _
    rw [vecMulVec_mulVec,hp,op_smul_eq_smul,one_smul]
  let b := fun j => a.toCoefficients.beta (B j)
  refine ⟨b,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  have eq : blend b (input a η θ x) = 0 := congrArg Prod.fst hx
  rw [blend_apply] at eq
  have out0 := congrArg (gammaOut a) eq
  change gammaOut a (∑ j, pairSource a η θ (x j)*a.toCoefficients.beta (B j)) = _ at out0
  rw [map_sum,map_zero] at out0
  simp only [mix_formula a η θ _ (he _),Fin.sum_univ_succ (f:=fun j : Fin 5 =>
    vecMulVec (B j *ᵥ θ) (x j).2),ht] at out0
  rw [show B 0 *ᵥ θ = 0 from (pair_base hC).2,zero_vecMulVec,zero_add] at out0
  have zero (i : Fin 4) : x i.succ = 0 := by
    have v : (x i.succ).2 = 0 := by
      funext j
      have h := congrArg (fun M => M i j) out0
      simpa [Matrix.sum_apply,vecMulVec,Pi.single_apply] using h
    have dead : pairSource a η θ (x i.succ) * y = 0 :=
      congrFun (congrArg Prod.snd hx) i.succ
    change (words a η (x i.succ).1 + words a θ (x i.succ).2)*y = 0 at dead
    rw [v,map_zero,add_zero] at dead
    have m := (A.prep.hnz _ (words_mem _ _ _) _ mem dead).resolve_right yn
    exact Prod.ext (words_injective _ _ A.prep.hη (m.trans (map_zero _).symm)) v
  change ∑ j, pairSource a η θ (x j) * b j = 0 at eq
  rw [Fin.sum_univ_succ] at eq
  simp only [zero,map_zero,zero_mul,Finset.sum_const_zero,add_zero] at eq
  have kill : pairSource a η θ (x 0) = 0 := by
    rw [source_formula] at eq ⊢
    rw [det _ eq,map_zero]
  funext j
  exact Fin.cases (source_inj a A.prep.hη out (kill.trans (map_zero _).symm)) zero j


end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Scene.pack_injective
