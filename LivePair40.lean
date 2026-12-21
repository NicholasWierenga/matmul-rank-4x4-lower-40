module

public import Blend40
public import LiftDet40

@[expose] public section

/-! For a live two-column incidence choose linear coordinates on
the eight-space and a right inverse for evaluation at θ. The
right inverse is carried along with the point under rescaling. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

abbrev Slots (K : Type*) := Many (Trial K)
abbrev Values (K : Type*) := Many (V K)
abbrev Base (a : Square K I) (η : V K) := Many (B0 a η)
abbrev Model (a : Square K I) (η : V K) :=
  (Slots K × Values K) ≃ₗ[K] Base a η

theorem model (a : Square K I) (hn : η ≠ 0) : Nonempty (Model a η) := by
  let _ : AddCommGroup (B0 a η) := Submodule.addCommGroup (R:=K) (M:=I → K) _
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  simp [Base,Values,Slots,Many,Trial,V,Module.finrank_prod,Module.finrank_pi_fintype,b_dim _ _ hn]

def target (a : Square K I) (η θ : V K) : Base a η →ₗ[K] Values K :=
  repeatMap ((readColumn a θ).domRestrict (B0 a η))

def assembly (a : Square K I) (η : V K) (b : Many (Word K I)) :
    Base a η →ₗ[K] Ambient K I :=
  ((blend b).comp (repeatMap (B0 a η).subtype)).prod (repeatMap (B0 a η).subtype)

def weight (y : I → K) : Module.End K (Ambient K I) :=
  (LinearMap.mulRight K y).prodMap LinearMap.id

theorem det_weight (y : I → K) : (weight y).det = ∏ i, y i := by
  have eq : LinearMap.mulRight K y =
      LinearMap.pi (fun i => (LinearMap.mulRight K (y i)).comp (LinearMap.proj i)) := rfl
  rw [weight,LinearMap.det_prodMap,LinearMap.det_id,mul_one,eq,
    LinearMap.det_pi (fun i => LinearMap.mulRight K (y i))]
  simp only [LinearMap.det_mulRight]

structure Incidence (a : Square K I) (η θ : V K) (y : I → K) : Prop where
  out : θ ∉ Submodule.span K {η}
  active : y ≠ 0
  base : y ∈ B0 a η
  hit : ∀ u : Trial K, pairSource a η θ u * y ∈ pairTarget a η θ

structure Point (a : Square K I) (η : V K) where
  θ : V K
  y : I → K
  out : θ ∉ Submodule.span K {η}
  live : ∀ i, y i ≠ 0
  base : y ∈ B0 a η
  T : Slots K →ₗ[K] Base a η
  R : Values K →ₗ[K] Base a η
  zero : ∀ x, target a η θ (T x) = 0
  right : ∀ z, target a η θ (R z) = z
  label : ∀ x j, (T x j).val = pairSource a η θ (x j) * y

theorem Incidence.point (P : Incidence a η θ y) (live : ∀ i, y i ≠ 0) :
    ∃ p : Point a η, p.θ = θ ∧ p.y = y := by
  have inside (v : Trial K) : pairSource a η θ v * y ∈ B0 a η := by
    obtain ⟨C,hC,e⟩ := P.hit v
    refine ⟨C,(mem_matricesInto _ _).mpr ?_,e⟩
    exact fun _ hz => ((mem_matricesInto _ _).mp hC hz).1
  let T₀ := ((LinearMap.mulRight K y).comp (pairSource a η θ)).codRestrict _ inside
  obtain ⟨h,ht,he⟩ := unit_separate θ η P.out
  let A := a.toCoefficients.beta.comp ((vecMulVecBilin K K).flip h)
  have mem (x : V K) : A x ∈ B0 a η := by
    refine ⟨vecMulVec x h,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ ((dotProduct_comm _ _).trans he)
  let R₀ := A.codRestrict (B0 a η) mem
  refine ⟨⟨θ,y,P.out,live,P.base,repeatMap T₀,repeatMap R₀,?_,?_,fun _ _ => rfl⟩,rfl,rfl⟩
  · intro x
    funext j
    change readColumn a θ (pairSource a η θ (x j) * y) = 0
    obtain ⟨C,hC,e⟩ := P.hit (x j)
    rw [← e,read_base]
    exact (pair_base hC).2
  intro z
  funext j
  change readColumn a θ (a.toCoefficients.beta (vecMulVec (z j) h)) = z j
  rw [read_base,vecMulVec_mulVec,ht,op_smul_eq_smul,one_smul]

namespace Point

variable (p : Point a η) (E : Model a η)

theorem link (b : Many (Word K I)) (x : Slots K) :
    assembly a η b (p.T x) = weight p.y (pack a η p.θ b p.y x) := by
  apply Prod.ext
  · change blend b (fun j => (p.T x j).val) = blend b (input a η p.θ x) * p.y
    rw [blend_apply,blend_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [p.label,mul_right_comm]
    rfl
  funext j
  exact p.label x j

def jac : K := (E.symm.toLinearMap.comp (p.T.coprod p.R)).det

theorem jac_ne (hn : η ≠ 0) : p.jac E ≠ 0 := by
  apply mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
  apply not_not.mpr
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,z⟩ h
  have eq : p.T x + p.R z = 0 := E.symm.injective (h.trans (map_zero E.symm).symm)
  have z0 := congrArg (target a η p.θ) eq
  rw [map_add,p.zero,p.right,map_zero,zero_add] at z0
  rw [z0,map_zero,add_zero] at eq
  refine Prod.ext ?_ z0
  funext j
  have dead : pairSource a η p.θ (x j) * p.y = 0 :=
    (p.label x j).symm.trans (congrArg Subtype.val (congrFun eq j))
  apply source_inj a hn p.out
  change pairSource a η p.θ (x j) = pairSource a η p.θ 0
  rw [map_zero]
  funext i
  exact (mul_eq_zero.mp (congrFun dead i)).resolve_right (p.live i)

def ratio : K := (∏ i, p.y i) / p.jac E

theorem ratio_ne (hn : η ≠ 0) : p.ratio E ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => p.live i)) (p.jac_ne E hn)

theorem identity (b : Many (Word K I)) (j : Slots K →ₗ[K] Ambient K I)
    (q : Ambient K I →ₗ[K] Slots K) (hq : ∀ x, q (j x) = x) (hn : η ≠ 0) :
    (LiftDet.completeMap j q (pack a η p.θ b p.y)).det * p.ratio E =
      (LiftDet.bottom j q E (assembly a η b) (target a η p.θ) (weight p.y)).det := by
  have eq := LiftDet.identity j q hq E _ _ _ _ p.T p.R p.zero p.right (p.link b)
  rw [det_weight] at eq
  rw [ratio,mul_div_assoc',mul_comm _ (∏ _, _)]
  exact (div_eq_iff (p.jac_ne E hn)).mpr eq

end Point

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Point.identity
