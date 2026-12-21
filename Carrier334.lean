module

public import Global334
public import TwoRank334

@[expose] public section

/-! A label whose sandwich leaves the reference image plane has
ranks two and two. Its one-dimensional first kernel is invariant
under the whole reference pencil. -/
namespace Rank334.Anchor
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} {L : PencilSpace K} (p : Anchor a L)

def Carries (D : Col K) (i : I) := ∃ x y, mix a i x D y ∉ p.X

theorem outside (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) (x : P K) (xn : x ≠ 0) :
    ∃ i y, mix a i x D y ∉ p.X := by
  by_contra! h
  obtain ⟨g,y,hy,hg⟩ := p.normal
  have e := mix_sum a D x g y
  rw [hy,one_smul] at e
  apply alt_ne D (L.inj D hd dn) x xn
  rw [← e]
  apply Finset.sum_eq_zero
  intro i _
  rw [hg _ (h i y),zero_smul]

variable [IsAlgClosed K] (h : Dense (Chosen a L 3)) (hr : Fintype.card I = 26)
  (D : Col K) (hd : D ∈ L.space) (i : I) (active : p.Carries D i)
include h hr hd active

theorem witness :
    ∃ x : P K, ∃ k : K, k ≠ 0 ∧
      (∀ F ∈ L.space, ∃ b : K, mix a i x F = k • p.A F + b • LinearMap.id) ∧
      ∃ y, mix a i x D y ∉ p.X := by
  obtain ⟨x,y,hy⟩ := active
  obtain ⟨k,e⟩ := p.standard h i x
  refine ⟨x,k,?_,e,y,hy⟩
  intro zero
  obtain ⟨c,hc⟩ := e D hd
  rw [zero,zero_smul,zero_add] at hc
  have cn : c ≠ 0 := by
    intro z
    apply hy
    rw [hc,z,zero_smul,LinearMap.zero_apply]
    exact p.X.zero_mem
  apply no_surj a L hr h i
  intro z
  have mem : z ∈ (mix a i x D).range := by
    rw [hc]
    exact ⟨c⁻¹ • z,by rw [LinearMap.smul_apply,LinearMap.id_apply,smul_inv_smul₀ cn]⟩
  exact mix_range a i x D mem

theorem both : Both a i := by
  obtain ⟨x,k,kn,e,_⟩ := p.witness h hr D hd i active
  obtain ⟨F,hf,_,gf,_⟩ := p.three_good
  obtain ⟨c,hc⟩ := e F hf
  have lo := two_rank p.X p.dim (p.A F) (mix a i x F) gf.1 gf.2 k c kn hc
  have v2 : (a.V i).rank = 2 :=
    le_antisymm (v_rank a L hr h i) (lo.trans (Submodule.finrank_mono (mix_range a i x F)))
  exact ⟨le_antisymm (first_cap a L h i v2) (lo.trans (mix_first a i x F)),v2⟩

theorem eigen (q : P K) (hq : q ∈ (a.U i).mulVecLin.ker) (qn : q ≠ 0) :
    (∀ F ∈ L.space, p.A F q ∈ Submodule.span K {q}) ∧ p.A D q ≠ 0 ∧
    q ∈ (p.A D).range := by
  obtain ⟨x,k,kn,e,y,yn⟩ := p.witness h hr D hd i active
  have eig (F) (hf : F ∈ L.space) (b : K)
      (eb : mix a i x F = k • p.A F + b • LinearMap.id) :
      k • p.A F q = -(b • q) := by
    have z := LinearMap.mem_ker.mp (mix_kernel a i x F hq)
    rw [eb] at z
    exact eq_neg_of_add_eq_zero_left z
  constructor
  · intro F hf
    obtain ⟨b,eb⟩ := e F hf
    apply (Submodule.smul_mem_iff _ kn).mp
    rw [eig F hf b eb]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  obtain ⟨b,eb⟩ := e D hd
  have bn : b ≠ 0 := by
    intro z
    apply yn
    rw [eb,z,zero_smul,add_zero,LinearMap.smul_apply]
    exact p.X.smul_mem k (p.into D ⟨y,rfl⟩)
  have val := eig D hd b eb
  constructor
  · intro z
    rw [z,smul_zero,eq_comm,neg_eq_zero] at val
    exact smul_ne_zero bn qn val
  apply (Submodule.smul_mem_iff _ bn).mp
  rw [← neg_mem_iff,← val]
  exact Submodule.smul_mem _ k ⟨q,rfl⟩

end
end Rank334.Anchor

#print axioms Rank334.Anchor.eigen
