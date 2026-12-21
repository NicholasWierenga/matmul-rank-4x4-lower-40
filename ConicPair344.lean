module

public import ThreeChain344

@[expose] public section

/-! Three first directions and a critical pair of conductor
words put the surviving labels on a conic. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

open Two
variable {a : Rect K I} {η : V K} {Y : Code K I}

def timesWord (a : Rect K I) (η : V K) (y : Y) :
    Three K →ₗ[K] (M a η * Y) :=
  ((LinearMap.mulRight K y.val).comp (rectWord a η)).codRestrict _
    (fun u => Submodule.mul_mem_mul ⟨_,(hyperplaneInput η u).property,rfl⟩ y.property)

structure Pair (a : Rect K I) (η : V K) (Y : Code K I) where
  t : Triple K (Three K)
  l : Y
  r : Y
  ln : l ≠ 0
  out : r ∉ Submodule.span K {l}
  step : rectWord a η t.q * l.val = rectWord a η t.p * r.val
  next : rectWord a η t.r * l.val = rectWord a η t.q * r.val

theorem pair [IsAlgClosed K] (n : Normal a η) (c : Critical (M a η) Y)
    (dy : finrank K Y = 2) : Nonempty (Pair a η Y) := by
  let _ : Nontrivial Y := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K Y)
  obtain ⟨l,ln⟩ := exists_ne (0 : Y)
  have proper : Submodule.span K {l} ≠ ⊤ := by
    intro h
    have d := finrank_span_singleton (K:=K) ln
    rw [h,finrank_top,dy] at d
    omega
  obtain ⟨r,_,out⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  have mem (u) : rectWord a η u ∈ M a η := by
    rw [← rectWord_range a η n.nonzero]
    exact ⟨u,rfl⟩
  have nz (u : Three K) (un : u ≠ 0) : rectWord a η u ≠ 0 :=
    fun h => un (rectWord_inj _ _ n.nonzero (h.trans (map_zero _).symm))
  have inj : Function.Injective (timesWord a η l) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u he
    exact rectWord_inj _ _ n.nonzero
      (((c.nz _ (mem u) _ l.property (congrArg Subtype.val he)).resolve_right
        (fun e => ln (Subtype.ext e))).trans (map_zero _).symm)
  have ind (u : Three K) (un : u ≠ 0) (k : K) :
      timesWord a η r u ≠ k • timesWord a η l u := by
    intro h
    have eq : rectWord a η u * r.val = k • (rectWord a η u * l.val) := congrArg Subtype.val h
    have zero : rectWord a η u * (r.val - k • l.val) = 0 := by
      rw [mul_sub,mul_smul_comm,eq,sub_self]
    have z := (c.nz _ (mem u) _ (Y.sub_mem r.property (Y.smul_mem k l.property))
      zero).resolve_left (nz u un)
    exact out (Submodule.mem_span_singleton.mpr ⟨k,Subtype.ext (sub_eq_zero.mp z).symm⟩)
  have de : finrank K (M a η * Y) = 4 := by
    have d := c.dim
    rw [sizeM _ _ n.nonzero,dy] at d
    omega
  obtain ⟨t,e₁,e₂⟩ := three_chain _ _ (by simp [Three]) de inj ind
  exact ⟨t,l,r,ln,out,congrArg Subtype.val e₁,congrArg Subtype.val e₂⟩

namespace Pair
variable (p : Pair a η Y)
include p

theorem span (dy : finrank K Y = 2) (w : Y) : ∃ x y : K, w = x • p.l + y • p.r := by
  have all : Submodule.span K {p.l} ⊔ Submodule.span K {p.r} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton p.out,finrank_span_singleton p.ln,dy]
  obtain ⟨_,h1,_,h2,rfl⟩ := Submodule.mem_sup.mp
    (show w ∈ Submodule.span K {p.l} ⊔ Submodule.span K {p.r} from all.ge Submodule.mem_top)
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp h2
  exact ⟨x,y,rfl⟩

theorem conic (dy : finrank K Y = 2) (i : I) (live : active Y i) :
    rectWord a η p.t.p i * rectWord a η p.t.r i = rectWord a η p.t.q i ^ 2 := by
  have h₁ := congrFun p.step i
  have h₂ := congrFun p.next i
  simp only [Pi.mul_apply] at h₁ h₂
  by_cases ln : p.l.val i = 0
  · have rn : p.r.val i ≠ 0 := by
      intro hh
      obtain ⟨w,hw,wn⟩ := live
      obtain ⟨x,y,eq⟩ := p.span dy ⟨w,hw⟩
      apply wn
      have e : w = x • p.l.val + y • p.r.val := congrArg Subtype.val eq
      simp [e,ln,hh]
    rw [ln,mul_zero] at h₁ h₂
    rw [(mul_eq_zero.mp h₁.symm).resolve_right rn,(mul_eq_zero.mp h₂.symm).resolve_right rn,
      zero_mul,zero_pow (by decide : 2 ≠ 0)]
  apply mul_right_cancel₀ ln
  rw [mul_assoc,h₂,sq,mul_assoc,h₁]
  ring

end Pair
end
end Rect33.Low
#print axioms Rect33.Low.pair
#print axioms Rect33.Low.Pair.conic
