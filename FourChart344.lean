module

public import FourPencil344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

structure Chart (a : Rect K I) (η : V K) where
  h : Frame a η
  p : Pencil a η
  f : Column a η
  g : Column a η
  fn : f ≠ 0
  independent : ∀ c : K, g ≠ c • f
  t : Triple K (Three K)
  fst : arrow f t.q = arrow g t.p
  snd : arrow f t.r = arrow g t.q
  live : ∀ i, rectWord a η t.p i ≠ 0

theorem arrow_sub (f g : Column a η) (c : K) (x : Three K) :
    arrow (g - c • f) x = arrow g x - c • arrow f x := by
  apply (dotProductEquiv K (Fin 4)).injective
  apply LinearMap.ext
  intro v
  change arrow (g - c • f) x ⬝ᵥ v = (arrow g x - c • arrow f x) ⬝ᵥ v
  rw [dotProduct_comm,dotProduct_comm _ v,dotProduct_sub,dotProduct_smul,
    arrow_val,arrow_val,arrow_val]
  rfl

theorem arrow_ind (p : Pencil a η) (f g : Column a η) (ind : ∀ c : K, g ≠ c • f)
    (x : Three K) (xn : x ≠ 0) (c : K) : arrow g x ≠ c • arrow f x := by
  intro e
  apply xn
  apply arrow_inj p _ (sub_ne_zero.mpr (ind c))
  rw [arrow_sub,e,sub_self,map_zero]

theorem chart [IsAlgClosed K] [CharZero K] (h : Frame a η) : Nonempty (Chart a η) := by
  have p := frame_pencil h
  have d := column_dim p
  let _ : Nontrivial (Column a η) := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K (Column a η))
  obtain ⟨f,fn⟩ := exists_ne (0 : Column a η)
  have proper : Submodule.span K {f} ≠ ⊤ := by
    intro eq
    have l := finrank_span_singleton (K:=K) fn
    rw [eq,finrank_top,d] at l
    omega
  obtain ⟨g,_,out⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  have ind (c) : g ≠ c • f := fun e => out (Submodule.mem_span_singleton.mpr ⟨c,e.symm⟩)
  obtain ⟨t,s₁,s₂⟩ := three_chain (arrow f) (arrow g) (by simp [Three]) (by simp [V])
    (arrow_inj p f fn) (arrow_ind p f g ind)
  have nz (i) : labelForm a η i ≠ 0 := by
    intro e
    have l := label_dim h.n i
    rw [e,LinearMap.ker_zero,finrank_top,show finrank K (Three K) = 3 by simp [Three]] at l
    omega
  obtain ⟨c,hc⟩ := (Set.finite_iUnion (fun i => t.avoid _ (nz i))).exists_notMem
  let F := f - (-c) • g
  have read (x) : arrow F x = arrow f x + c • arrow g x := by
    unfold F
    rw [arrow_sub,neg_smul,sub_neg_eq_add]
  have fn' : F ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    by_cases cn : -c = 0
    · exact fn (by rw [eq,cn,zero_smul])
    exact ind (-c)⁻¹ (by rw [eq,inv_smul_smul₀ cn])
  have indep (x : K) : g ≠ x • F := by
    intro e
    have eq : (1 + x * -c) • g = x • f := by
      rw [add_smul,one_smul,mul_smul,← eq_sub_iff_add_eq]
      simpa only [F,smul_sub] using e
    by_cases en : 1 + x * -c = 0
    · rw [en,zero_smul] at eq
      have z := (smul_eq_zero.mp eq.symm).resolve_right fn
      simp [z] at en
    exact ind ((1 + x * -c)⁻¹ * x) (by rw [mul_smul,← eq,inv_smul_smul₀ en])
  refine ⟨h,p,F,g,fn',indep,t.shift c,?_,?_,?_⟩
  · simp only [Triple.shift,read,map_add,map_smul,s₁,s₂]
    module
  · simp only [Triple.shift,read,map_add,map_smul,s₂]
  intro i
  rw [← label_eval]
  exact fun z => hc (Set.mem_iUnion.mpr ⟨i,z⟩)

namespace Chart
variable (c : Chart a η)

theorem pair (u : Column a η) : ∃ x y : K, u = x • c.f + y • c.g := by
  have out : c.g ∉ Submodule.span K {c.f} := by
    intro mem
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp mem
    exact c.independent b hb.symm
  have top : Submodule.span K {c.f} ⊔ Submodule.span K {c.g} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton c.fn,column_dim c.p]
  obtain ⟨_,h1,_,h2,rfl⟩ := Submodule.mem_sup.mp (top.ge (Submodule.mem_top (x:=u)))
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp h2
  exact ⟨x,y,rfl⟩

abbrev A := arrow c.f
abbrev B' := arrow c.g

theorem end_out [IsAlgClosed K] : c.B' c.t.r ∉ c.A.range := by
  intro bad
  have sub : c.B'.range ≤ c.A.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,v,w,rfl⟩ := c.t.span x
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    exact c.A.range.add_mem (c.A.range.add_mem
      (c.A.range.smul_mem u ⟨_,c.fst⟩) (c.A.range.smul_mem v ⟨_,c.snd⟩))
      (c.A.range.smul_mem w bad)
  let R : End K (Three K) := c.A.leftInverse.comp c.B'
  obtain ⟨k,hk⟩ := R.exists_eigenvalue
  obtain ⟨v,hv⟩ := hk.exists_hasEigenvector
  apply arrow_ind c.p c.f c.g c.independent v hv.2 k
  obtain ⟨z,hz⟩ := sub (show c.B' v ∈ c.B'.range from ⟨_,rfl⟩)
  have eq : c.A.leftInverse (c.B' v) = k • v := hv.apply_eq_smul
  rw [← hz,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (arrow_inj c.p c.f c.fn))] at eq
  rw [← show c.A z = arrow c.g v from hz,eq,map_smul]
  
theorem columns [IsAlgClosed K] (v : V K) : ∃ b d e k : K,
    v = b • c.A c.t.p + d • c.A c.t.q + e • c.A c.t.r + k • c.B' c.t.r := by
  have top : c.A.range ⊔ Submodule.span K {c.B' c.t.r} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton c.end_out,LinearMap.finrank_range_of_inj
      (arrow_inj c.p c.f c.fn)]
    simp [V,Three]
  obtain ⟨_,⟨u,rfl⟩,_,h,rfl⟩ := Submodule.mem_sup.mp (top.ge (Submodule.mem_top (x:=v)))
  obtain ⟨b,d,e,rfl⟩ := c.t.span u
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨b,d,e,k,by rw [map_add,map_add,map_smul,map_smul,map_smul]⟩

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.columns

