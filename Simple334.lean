module

public import Cases334

@[expose] public section

/-! A two-dimensional space of joint symmetrizers can realize at
most two different normalized first factors of simple members when
there is no common blocked row. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K A F : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup F] [Module K F]
  (B : A →ₗ[K] P K →ₗ[K] S K →ₗ[K] F)
  (free : ∀ y, (∀ z u, B z u y = 0) → y = 0)

abbrev Form3 (K : Type*) [Field K] := P K →ₗ[K] K

section
variable (H : Submodule K (P K →ₗ[K] S K)) (t : P K)

def simpleAt (f : Form3 K) : Prop :=
  f t = 1 ∧ ∃ C ∈ H, C ≠ 0 ∧ ∀ u, C u = f u • C t

theorem simple_live (C : P K →ₗ[K] S K) (cn : C ≠ 0) (f : Form3 K)
    (h : ∀ u, C u = f u • C t) : C t ≠ 0 := by
  intro he
  apply cn
  apply LinearMap.ext
  intro u
  rw [h u,he,smul_zero];rfl

include free in
theorem different_images
    (C D : P K →ₗ[K] S K) (hc : C ∈ jointSymmetrizer B) (hd : D ∈ jointSymmetrizer B)
    (cn : C ≠ 0) (f g : Form3 K)
    (h : ∀ u, C u = f u • C t) (k : ∀ u, D u = g u • D t) (ne : f ≠ g) :
    C t ∉ Submodule.span K {D t} := by
  intro mem
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  have left (z : A) (x : P K) : B z x (C t) = f x • B z t (C t) := by
    rw [hc z x t,h x,map_smul]
  have right (z : A) (x : P K) : B z x (C t) = g x • B z t (C t) := by
    rw [← ha,map_smul,hd z x t,k x,map_smul,map_smul,smul_comm]
  apply simple_live t C cn f h
  apply free
  intro z x
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ g v := by
    by_contra! e
    exact ne (LinearMap.ext e)
  have zero : (f v - g v) • B z t (C t) = 0 := by
    rw [sub_smul,← left z v,← right z v,sub_self]
  have hz := (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hv)
  rw [left z x,hz,smul_zero]

theorem same_first (C D : P K →ₗ[K] S K) (cn : C ≠ 0)
    (f g : Form3 K)
    (h : ∀ u, C u = f u • C t) (k : ∀ u, D u = g u • D t)
    (e : C ∈ Submodule.span K {D}) : f = g := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp e
  apply LinearMap.ext
  intro u
  have eq : g u • C t = C u := by
    rw [← ha,LinearMap.smul_apply,LinearMap.smul_apply,k u,smul_comm]
  have z : (f u - g u) • C t = 0 := by rw [sub_smul,eq,← h u,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right (simple_live t C cn f h))

include free in
theorem at_most_two (hs : H ≤ jointSymmetrizer B) (dim : finrank K H = 2)
    (f g k : Form3 K) (hf : simpleAt H t f) (hg : simpleAt H t g) (hk : simpleAt H t k)
    (fg : f ≠ g) (fk : f ≠ k) (gk : g ≠ k) : False := by
  obtain ⟨_,C,hC,cn,c⟩ := hf
  obtain ⟨_,D,hD,dn,d⟩ := hg
  obtain ⟨_,E,hE,en,e⟩ := hk
  have ne : C ∉ Submodule.span K {D} := fun h => fg (same_first t C D cn f g c d h)
  have p : Submodule.span K {D} ⊔ Submodule.span K {C} = H := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hD)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hC))
    rw [Submodule.finrank_sup_span_singleton ne,finrank_span_singleton dn,dim]
  have hp : E ∈ Submodule.span K {D} ⊔ Submodule.span K {C} := p.symm ▸ hE
  obtain ⟨_,hx,_,hy,he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have bn : b ≠ 0 := by
    intro z
    rw [z,zero_smul,add_zero] at he
    exact gk (same_first t E D en k g e d (Submodule.mem_span_singleton.mpr ⟨a,he⟩)).symm
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ k v := by
    by_contra! h
    exact fk (LinearMap.ext h)
  have hn : b * (f v - k v) ≠ 0 := mul_ne_zero bn (sub_ne_zero.mpr hv)
  have ev := e v
  rw [← he,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,c v,d v] at ev
  apply different_images B free t C D (hs hC) (hs hD) cn f g c d fg
  apply (Submodule.smul_mem_iff _ hn).mp
  have eq : (b * (f v - k v)) • C t = (a * (k v - g v)) • D t := by
    rw [mul_smul,mul_smul,sub_smul,sub_smul,smul_sub,smul_sub]
    rw [smul_add,smul_comm (k v) a,smul_comm (k v) b] at ev
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      rw [add_comm (b • (f v • C t)),ev,add_comm])
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end
end
end Rank334

#print axioms Rank334.at_most_two
