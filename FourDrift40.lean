module

public import FourValues40

@[expose] public section

/-! When the projected second conductor has dimension four, the varying spaces of defects have at most five dimensions in total. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


structure Drift (a : Square K I) (η : V K) (S : Set (V K)) (v : V K) : Prop where
  window : Window a η S 4
  core : finrank K (fullZ a η) ≤ 2
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0

namespace Drift
variable (A : Drift a η S v)
include A
theorem band : FourBand (globalDefect a η) v S := by
  refine ⟨fun f hf g _ => A.window.line f hf g,A.good,?_,?_⟩
  · intro f hf
    rw [global_fibre,A.window.dim _ hf]
  rw [global_ker A.window.prep.hη]
  exact A.core

theorem prod_le : Rank344.M a η * pool a η S ≤ lifted a η S v := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨B,hB,rfl⟩ y hy
  obtain ⟨w,hw⟩ := hyperplaneInput_surjective η A.window.prep.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η w).val = B from congrArg Subtype.val hw]
  change globalDefect a η y w ∈ defects a η S v
  have work : pool a η S ≤ (defects a η S v).comap ((globalDefect a η).flip w) := by
    apply iSup_le
    intro g z hz
    change globalDefect a η z w ∈ defects a η S v
    rw [fibre_value (globalDefect a η) g.val z hz v (A.good _ g.property) w]
    exact Submodule.smul_mem _ _ ⟨z,fibre_in _ _ g.property hz,rfl⟩
  exact work hy

theorem upper : finrank K (lifted a η S v) ≤ 12 + finrank K (defects a η S v) :=
  extend_upper A.window.prep.hη _

theorem pool_le : pool a η S ≤ lifted a η S v :=
  (le_mul_of_one_mem _ _ A.window.prep.h1).trans A.prod_le

theorem pool_cap : finrank K (pool a η S) ≤ 12 + finrank K (defects a η S v) :=
  (Submodule.finrank_mono A.pool_le).trans A.upper


variable [Infinite K]

theorem five : finrank K (defects a η S v) ≤ 5 :=
  A.band.five_values A.window.line A.window.live A.pool_cap

theorem near (b : ℕ) (bb : 3 ≤ b) (bt : b ≤ 4)
    (hb : b ≤ finrank K (defects a η S v)) :
    finrank K (lifted a η S v) + b ≤ finrank K (inner a η S v) + 5 := by
  have low := A.band.lower A.window.line A.window.live b bb bt hb
  have sub : pool a η S ≤ inner a η S v := fun _ hx => mem_conductor.mpr
    (fun _ hm => A.prod_le (Submodule.mul_mem_mul hm hx))
  have big : 7 + b + finrank K (defects a η S v) ≤ finrank K (inner a η S v) :=
    low.trans (Submodule.finrank_mono sub)
  have upper := A.upper
  omega

open High39.Last.Setting

theorem answer_bound (hf : f ∈ S) (zero : f ⬝ᵥ r = 0) :
    finrank K ((answer a η r).domRestrict (lifted a η S v)).range ≤ 3 := by
  let L := lifted a η S v
  let T := (answer a η r).domRestrict L
  let H := T.ker.map L.subtype
  have base : B0 a η ≤ H := by
    intro x hx
    exact ⟨⟨x,base_in hx⟩,quiet_iff.mp (base_quiet A.window.prep hx) r,rfl⟩
  have sub : values (globalDefect a η) v f ≤ H.map (B0 a η).mkQ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨⟨_,lift_in hf hz⟩,kill A.window.prep hz v r zero,rfl⟩,rfl⟩
  have low := Submodule.finrank_mono sub
  have dim := count_kernel (B0 a η).mkQ H
  rw [Submodule.ker_mkQ,inf_eq_right.mpr base,b_dim _ _ A.window.prep.hη] at dim
  have ker : finrank K H = finrank K T.ker := Submodule.finrank_map_subtype_eq _ _
  have pos := A.band.values_dim f hf
  have core := A.band.core
  rw [ker] at dim
  have eq := T.finrank_range_add_finrank_ker
  rw [← dim] at eq
  have cap : finrank K L ≤ 12 + finrank K (defects a η S v) := A.upper
  have d := A.five
  change finrank K T.range ≤ 3
  have g : 2 ≤ finrank K (H.map (B0 a η).mkQ) :=
    (show 2 ≤ finrank K (values (globalDefect a η) v f) from by omega).trans low
  have high : finrank K T.range + (2 + 12) ≤ 12 + 5 :=
    (Nat.add_le_add_left (Nat.add_le_add_right g 12) _).trans
      (eq.le.trans (cap.trans (Nat.add_le_add_left d 12)))
  exact Nat.le_of_add_le_add_right high

theorem obstruction (hf : f ∈ S) (zero : f ⬝ᵥ r = 0) (rn : r ≠ 0)
    (cover : ∀ B : M4 K, ∃ x ∈ lifted a η S v, answer a η r x = answer a η r (a.toCoefficients.beta B)) :
    False := by
  let D : V K →ₗ[K] M4 K := (vecMulVecBilin K K).flip r
  have inj : Function.Injective D := (injective_iff_map_eq_zero D).mpr
    (fun x h => ((outerProduct_eq_zero_iff x r).mp h).resolve_right rn)
  have sub : D.range ≤ ((answer a η r).domRestrict (lifted a η S v)).range := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ A.window.prep.hη
    obtain ⟨x,hx,e⟩ := cover (vecMulVec y g)
    refine ⟨⟨x,hx⟩,?_⟩
    change answer a η r x = vecMulVec y r
    rw [e]
    change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) *
      a.toCoefficients.beta (vecMulVec y g)) = vecMulVec y r
    rw [gammaOut_mul,mul_vecMulVec,vecMulVec_mulVec,hg,op_smul_eq_smul,one_smul]
  have bad := (Submodule.finrank_mono sub).trans (A.answer_bound hf zero)
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at bad
  contradiction



theorem control_out (P : Submodule K (V K)) (dp : finrank K P ≤ 3)
    (D : Submodule K (I → K)) (base : B0 a η ≤ D)
    (all : ∀ f ∈ S, f ∉ P → ∀ z ∈ fibre (globalDefect a η) f, words a η v * z ∈ D) :
    lifted a η S v ≤ D := by
  obtain ⟨g,hg,out⟩ := Band.escape A.window.line A.window.live dp
  apply control D base
  intro f hf
  by_cases fp : f ∈ P
  · change fibre (globalDefect a η) f ≤ D.comap (LinearMap.mulLeft K (words a η v))
    apply A.band.specialize_many f hf g hg {0} (Set.finite_singleton _)
    intro t tn h
    have off : f+t • g ∉ P := fun e => out ((Submodule.smul_mem_iff P
      (show t ≠ 0 from tn)).mp ((Submodule.add_mem_iff_right P fp).mp e))
    exact all _ h off
  exact all _ hf fp



variable (speaks : ¬ lifted a η S v ≤ quiet a η)
include speaks

theorem axis_step (P : Submodule K (V K)) (dp : finrank K P ≤ 3) :
    ∃ R : Submodule K (V K), finrank K R = finrank K P + 1 ∧
      along a η S v P < along a η S v R := by
  by_contra no
  apply speaks
  apply A.control_out P dp (quiet a η) (base_quiet A.window.prep)
  intro f hf out z hz
  let R := P ⊔ Submodule.span K {f}
  have sub : P ≤ R := le_sup_left
  have incl : along a η S v P ≤ along a η S v R := fun x hx =>
    ⟨hx.1,fun u hu => hx.2 u (fun g hg => hu _ (sub hg))⟩
  have back : along a η S v R ≤ along a η S v P :=
    by_contra (fun e => no ⟨R,Submodule.finrank_sup_span_singleton out,lt_of_le_not_ge incl e⟩)
  apply off_axis A.window.prep out hz (S:=S)
  have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
    (Submodule.subset_span (Set.mem_singleton f))
  exact back ⟨lift_in hf hz,fun u hu => kill A.window.prep hz v u (hu _ fr)⟩

theorem axis_cap (P : Submodule K (V K)) (dp : finrank K P = 1) :
    finrank K (along a η S v P) ≤ 14 := by
  obtain ⟨U,du,pu⟩ := A.axis_step speaks P (by omega)
  obtain ⟨R,dr,ur⟩ := A.axis_step speaks U (by omega)
  obtain ⟨T,dt,rt⟩ := A.axis_step speaks R (by omega)
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have l₂ := Submodule.finrank_lt_finrank_of_lt ur
  have l₃ := Submodule.finrank_lt_finrank_of_lt rt
  have sub : along a η S v T ≤ lifted a η S v := fun _ hx => hx.1
  have hi := (Submodule.finrank_mono sub).trans A.upper
  have cap := A.five
  omega


variable {G : Set I}

theorem class_cap (same : Class a η G)
    (i : I) (hi : i ∈ G) :
    finrank K (coordinateSection K (lifted a η S v) G) ≤ 2 := by
  let E := coordinateSection K (lifted a η S v) G
  let P := Submodule.span K {pts a η i}
  have pn : pts a η i ≠ 0 := by
    obtain ⟨r,ru⟩ := a.exists_normalizing_row η A.window.prep.hη A.window.prep.h1
    intro h
    have hu := ru i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at hu
    exact zero_ne_one hu
  have dp : finrank K P = 1 := finrank_span_singleton pn
  have sub : E ≤ along a η S v P := by
    intro x hx
    refine ⟨(mem_coordinateSection.mp hx).1,?_⟩
    intro u hu
    change gammaOut a (words a η u * x) = 0
    rw [class_away same i hi hx u (hu _ (Submodule.subset_span (Set.mem_singleton _))),map_zero]
  have eq : (E ⊓ B0 a η : Submodule K (I → K)) = ⊥ := by
    let H := coordinateHyperplane (pts a η i)
    have non : H ≠ ⊥ := by
      have d : finrank K H + 1 = 4 := hyper_dim _ pn
      intro h
      rw [h,finrank_bot] at d
      contradiction
    obtain ⟨u,hu,un⟩ := H.ne_bot_iff.mp non
    have wn : words a η u ≠ 0 :=
      fun h => un (words_injective _ _ A.window.prep.hη (h.trans (map_zero _).symm))
    apply eq_bot_iff.mpr
    intro x hx
    exact (A.window.prep.hnz _ (words_mem _ _ u) x hx.2
      (class_away same i hi hx.1 u hu)).resolve_left wn
  have low := Submodule.finrank_sup_add_finrank_inf_eq E (B0 a η)
  rw [eq,finrank_bot,b_dim _ _ A.window.prep.hη] at low
  have cap := (Submodule.finrank_mono (sup_le sub (along_base A.window.prep P))).trans
    (A.axis_cap speaks P dp)
  change finrank K E ≤ 2
  omega



theorem four : 4 ≤ finrank K (defects a η S v) := by
  obtain ⟨P,dp,rise⟩ := A.axis_step speaks ⊥ (by rw [finrank_bot];decide)
  rw [finrank_bot,zero_add] at dp
  obtain ⟨U,du,pu⟩ := A.axis_step speaks P (by omega)
  obtain ⟨R,dr,ur⟩ := A.axis_step speaks U (by omega)
  obtain ⟨T,dt,rt⟩ := A.axis_step speaks R (by omega)
  have l₀ := Submodule.finrank_lt_finrank_of_lt rise
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have l₂ := Submodule.finrank_lt_finrank_of_lt ur
  have l₃ := Submodule.finrank_lt_finrank_of_lt rt
  have sub : along a η S v T ≤ lifted a η S v := fun _ hx => hx.1
  have hi := (Submodule.finrank_mono sub).trans A.upper
  have lo := Submodule.finrank_mono (along_base (S:=S) (v:=v) A.window.prep ⊥)
  rw [b_dim _ _ A.window.prep.hη] at lo
  omega

end Drift

end
end Length39.Four
