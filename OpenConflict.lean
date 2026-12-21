module

public import PatchOverlap

@[expose] public section

/-! Agreement on every direction of a nonempty open set
would already suffice for the impossible extension. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

namespace Anchor
variable [IsAlgClosed K] (A : Anchor a η r S)
include A

theorem open_conflict (op : OpenLine K U) (ne : U.Nonempty)
    (same : ∀ f g, Here S r f → Here S r g → ∀ (D : Located a η f) (E : Located a η g),
      D.row = r → E.row = r → ∀ x ∈ U, f ⬝ᵥ x = 0 → g ⬝ᵥ x = 0 → D.ops x = E.ops x) :
    False := by
  have meet (p q : V K) (hp : Here S r p) (hq : Here S r q)
      (D : Located a η p) (E : Located a η q) (ed : D.row = r) (ee : E.row = r)
      (ax : ∃ w ∈ U, p ⬝ᵥ w = 0 ∧ q ⬝ᵥ w = 0)
      (x : V K) (hx : p ⬝ᵥ x = 0) (hy : q ⬝ᵥ x = 0) : D.ops x = E.ops x := by
    obtain ⟨w,hw,wp,wq⟩ := ax
    obtain ⟨c,nz,hc⟩ := op.line _ hw x
    have inc (v : V K) (hv : v ⬝ᵥ w = 0) (vx : v ⬝ᵥ x = 0) : v ⬝ᵥ (w+c • x) = 0 := by
      rw [dotProduct_add,dotProduct_smul,hv,vx,smul_zero,zero_add]
    have rel := same p q hp hq D E ed ee _ hc (inc _ wp hx) (inc _ wq hy)
    rw [map_add,map_add,map_smul,map_smul,same p q hp hq D E ed ee w hw wp wq,
      add_right_inj] at rel
    exact smul_right_injective _ nz rel
  obtain ⟨f,hf,z,hz,zo,fz⟩ := A.open_row op ne
  obtain ⟨g,hg,out,gz⟩ := A.over f hf z fz
  obtain ⟨F,ef⟩ := A.locate _ hf.1 hf.2
  obtain ⟨G,eg⟩ := A.locate _ hg.1 hg.2
  obtain ⟨P,pf,pg⟩ := join_two (Y:=End K (V K)) out F.ops G.ops
    (meet _ _ hf hg F G ef eg ⟨z,hz,fz,gz⟩)
  obtain ⟨T,B,sub,ok⟩ := A.common_patch op hz zo hf hg fz gz out
  apply B.no_extension P
  intro k hk
  obtain ⟨H,eh⟩ := B.locate _ hk.1 hk.2
  obtain ⟨nz,v,w⟩ := ok _ hk.1
  have ks : Here S r k := ⟨sub hk.1,hk.2⟩
  refine ⟨H,eh,?_⟩
  intro x hx
  obtain ⟨u,y,fu,gy,ku,ky,e⟩ := split_again out fz gz nz hx
  rw [← e,map_add,map_add,pf _ fu,pg _ gy,
    ← meet _ _ ks hf H F eh ef v _ ku fu,← meet _ _ ks hg H G eh eg w _ ky gy]

end Anchor
end
end Five39
