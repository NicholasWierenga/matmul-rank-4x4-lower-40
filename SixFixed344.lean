module

public import SixDense344
public import SixStationary344
public import SixFive344

@[expose] public section

/-! A fixed finite incidence pattern on a dense set forces every
active first label to have rank one, and puts each conic label
on the same fixed conic for every middle direction. -/

namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart

variable [IsAlgClosed K] [CharZero K]

def realized (a : Rect K I) (key : Key I) (y : V K) : Prop :=
  ∃ (c : I → Kˣ) (b : Chart (a.rescale c) y) (s : Spec b), s.key = key

theorem enough (hr : Fintype.card I = 32) (hn : a.toCoefficients.NonzeroTerms)
    (many : Thick (fun y => ∃ c, Frame (a.rescale c) y)) :
    ∃ k, Thick (realized a k) := by
  apply thick_piece
  intro p pn
  obtain ⟨θ,⟨c,r⟩,open'⟩ := many p pn
  obtain ⟨b⟩ := chart r
  obtain ⟨s⟩ := spectrum b hr (fun i => (hn i).2.1)
  exact ⟨θ,⟨s.key,c,b,s,rfl⟩,open'⟩

omit [IsAlgClosed K] [CharZero K] in
theorem word_form (a : Rect K I) (u : Three K) (i : I) :
    ∃ l : Dual K (V K), ∀ x, l x = rectWord a x u i :=
  ⟨(dotProductBilin K K u).comp (a.U i).mulVecLin,fun _ => (rectWord_value _ _ _ _).symm⟩

namespace Spec
variable {c : I → Kˣ} {h : Chart (a.rescale c) η} {s : Spec h}
variable (many : Thick (realized a s.key))
include many

theorem fixed_word (i : I) (hi : i ∈ liveSet (a.rescale c) η)
    (x : V K) : ∃ d : K, ∀ u, rectWord a x u i = d * rectWord a η u i := by
  have base : rectWord a η h.t.p i ≠ 0 := by
    have e := h.live i
    rw [scaled_word] at e
    exact right_ne_zero_of_mul e
  refine ⟨rectWord a x h.t.p i / rectWord a η h.t.p i,?_⟩
  intro u
  let r := rectWord a η u i / rectWord a η h.t.p i
  let v := u - r • h.t.p
  have van : rectWord a η v i = 0 := by
    rw [show v = u - r • h.t.p from rfl,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      show r = rectWord a η u i / rectWord a η h.t.p i from rfl,div_mul_cancel₀ _ base,sub_self]
  obtain ⟨l,hl⟩ := word_form a v i
  have z : l x = 0 := by
    apply many.linear
    rintro θ ⟨c',b',s',eq⟩
    rw [hl]
    exact steady_raw eq.symm i hi v van
  rw [hl,show v = u - r • h.t.p from rfl,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_eq_zero] at z
  rw [z]
  unfold r
  ring

theorem live_rank (i : I) (hi : i ∈ liveSet (a.rescale c) η) :
    (a.U i).rank ≤ 1 := by
  have sub : (a.U i).mulVecLin.range ≤ Submodule.span K {points a η i} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨d,hd⟩ := fixed_word many i hi x
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d,?_⟩
    funext j
    have e := hd (Pi.single j 1)
    rw [rectWord_value,rectWord_value,single_dotProduct,single_dotProduct,one_mul,one_mul] at e
    exact e.symm
  have b := finrank_span_le_card (R:=K) {points a η i}
  rw [Set.toFinset_singleton,Finset.card_singleton] at b
  exact (Submodule.finrank_mono sub).trans b

theorem on_all (i : I) (on : h.onConic i) (x : V K) :
    rectWord a x h.t.p i * rectWord a x h.t.r i = rectWord a x h.t.q i ^ 2 := by
  obtain ⟨p,hp⟩ := word_form a h.t.p i
  obtain ⟨q,hq⟩ := word_form a h.t.q i
  obtain ⟨r,hr⟩ := word_form a h.t.r i
  rw [← hp,← hq,← hr]
  apply many.conic
  rintro θ ⟨c',b',s',eq⟩
  rw [hp,hq,hr]
  have aux (j : I) (hj : j ∈ liveSet (a.rescale c') θ) :
      rectWord (a.rescale c') θ h.t.p j * rectWord (a.rescale c') θ h.t.r j =
        rectWord (a.rescale c') θ h.t.q j ^ 2 := by
    have mem : j ∈ liveSet (a.rescale c) η := (live_eq eq).le hj
    obtain ⟨d,hd⟩ := fixed_word many j mem θ
    have e := (h.on_iff j).mp (h.active_on j mem)
    rw [scaled_word,scaled_word,scaled_word,mul_pow,mul_mul_mul_comm,← sq] at e
    have e' := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero _)) e
    rw [scaled_word,scaled_word,scaled_word,hd,hd,hd]
    linear_combination (((c' j)⁻¹ : Kˣ).val * d)^2 * e'
  have e := s'.extend_conic _ _ _ aux i ((conic_eq eq i).mpr on)
  rw [scaled_word,scaled_word,scaled_word,mul_pow,mul_mul_mul_comm,← sq] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero _)) e

theorem rank_two (i : I) (on : h.onConic i) : (a.U i).rank ≤ 2 := by
  by_contra! big
  have sur : Function.Surjective (a.U i).mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact big
  apply h.no_global s.hr
  intro j
  obtain ⟨x,hx⟩ := sur (a.U j *ᵥ η)
  have same (u : Three K) : rectWord a η u j = rectWord a x u i := by
    rw [rectWord_value,rectWord_value,points,points,← hx]
    rfl
  rw [h.on_iff,scaled_word,scaled_word,scaled_word,same,same,same]
  linear_combination (((c j)⁻¹ : Kˣ).val)^2 * on_all many i on x

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.rank_two

