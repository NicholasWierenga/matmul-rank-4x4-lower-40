module

public import HighBounds344

@[expose] public section

/-! Dual evaluations at a rank-three point. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

abbrev Form (K : Type*) [Field K] := Module.Dual K (Three K)
abbrev Response (K Y : Type*) [Field K] [AddCommGroup Y] [Module K Y] :=
  Three K →ₗ[K] V K →ₗ[K] Y

abbrev hyper (u : Three K) := (Submodule.span K {u}).dualAnnihilator

theorem mem_hyper {u : Three K} {f : Form K} : f ∈ hyper u ↔ f u = 0 := by
  rw [hyper,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)
  intro h y hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul,h,smul_zero]

theorem hyper_size (u : Three K) (un : u ≠ 0) : finrank K (hyper u) = 2 := by
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span K {u})
  rw [finrank_span_singleton un,show finrank K (Three K) = 3 by simp [Three]] at d
  unfold hyper
  omega

variable (B : Response K Y) (u : Three K) (b : V K)

abbrev fiber := (B u).range.dualAnnihilator

def mark : Module.Dual K Y →ₗ[K] Form K where
  toFun f := f.comp (B.flip b)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def Drop := u ≠ 0 ∧ ∃ x : V K, x ≠ 0 ∧ B u x = 0

structure Regular : Prop where
  size : finrank K Y = 5
  cap : ∀ v, v ≠ 0 → finrank K (B v).ker ≤ 1
  full : ∀ p : Form K, p ≠ 0 → ∃ v, p v = 0 ∧ Function.Injective (B v)
  separates : ∀ v x, v ≠ 0 → x ≠ 0 → B v x = 0 →
    hyper v ≤ (fiber B v).map (mark B x)

variable {B u b}

omit [FiniteDimensional K Y] in
theorem fiber_iff {f : Module.Dual K Y} :
    f ∈ fiber B u ↔ ∀ y, f (B u y) = 0 := by
  rw [fiber,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h y => h _ ⟨y,rfl⟩
  rintro h _ ⟨y,rfl⟩
  exact h y

omit [FiniteDimensional K Y] in
theorem mark_sub : (fiber B u).map (mark B b) ≤ hyper u := by
  rintro _ ⟨f,hf,rfl⟩
  exact mem_hyper.mpr (fiber_iff.mp hf b)

omit [FiniteDimensional K Y] in
theorem rank_three (cap : ∀ v, v ≠ 0 → finrank K (B v).ker ≤ 1) (d : Drop B u) :
    finrank K (B u).range = 3 := by
  obtain ⟨un,x,xn,e⟩ := d
  have pos := Submodule.one_le_finrank_iff.mpr
    ((B u).ker.ne_bot_iff.mpr ⟨x,LinearMap.mem_ker.mpr e,xn⟩)
  have hi := cap u un
  have eq := (B u).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at eq
  omega

variable (reg : Regular B) (un : u ≠ 0) (bn : b ≠ 0) (e : B u b = 0)
include reg un bn e

theorem fiber_size : finrank K (fiber B u) = 2 := by
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (B u).range
  rw [reg.size,rank_three reg.cap ⟨un,b,bn,e⟩] at d
  unfold fiber
  omega

local instance : AddCommGroup (fiber B u) :=
  Submodule.addCommGroup (R := K) (M := Dual K Y) _

theorem mark_inj : Set.InjOn (mark B b) (fiber B u) := by
  let A := (mark B b).domRestrict (fiber B u)
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=fiber B u) (V₂:=Form K) A
  have d : finrank K A.range = 2 := by
    rw [show A = (mark B b).domRestrict (fiber B u) from rfl,
      LinearMap.range_domRestrict,le_antisymm mark_sub (reg.separates u b un bn e),hyper_size u un]
  rw [fiber_size reg un bn e,d] at eq
  have inj := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (show finrank K A.ker = 0 by omega))
  intro f hf g hg h
  exact congrArg Subtype.val (inj (show A ⟨f,hf⟩ = A ⟨g,hg⟩ from h))

omit [FiniteDimensional K Y] in
theorem transverse (v : Three K) (out : v ∉ Submodule.span K {u}) :
    B v b ∉ (B u).range := by
  obtain ⟨p,pn,hp⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨f,hf,ef⟩ := reg.separates u b un bn e
    (show p ∈ hyper u by rw [hyper,Submodule.mem_dualAnnihilator];exact fun _ h => hp h)
  rintro ⟨x,hx⟩
  apply pn
  rw [← ef]
  change f (B v b) = 0
  rw [← hx]
  exact fiber_iff.mp hf x

end
end Rect33.Five

#print axioms Rect33.Five.mark_inj
#print axioms Rect33.Five.transverse

