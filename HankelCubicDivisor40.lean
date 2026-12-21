module

public import FormRelations40

@[expose] public section

/-! Binary quintics with at most five independent quadratic multiples
share a homogeneous cubic factor. The affine coordinate retains factors
at infinity through the prescribed degree bounds. -/
namespace Length39.Hankel
open Module Polynomial Length39.Small.Forms
noncomputable section
variable {K : Type*} [Field K]

theorem extend_twice (P : Submodule K K[X]) :
    extend (extend P) ≤ H K 2 * P := by
  have one : (1 : K[X]) ∈ H K 2 := hom.mpr (by simp)
  have x : (X : K[X]) ∈ H K 2 := hom.mpr (by rw [natDegree_X];decide)
  have xx : (X : K[X]) * X ∈ H K 2 := Small.Forms.mul
    (n:=1) (m:=1) (hom.mpr (by rw [natDegree_X])) (hom.mpr (by rw [natDegree_X]))
  refine extend_le (extend_le ?_ (fun p hp => Submodule.mul_mem_mul x hp)) ?_
  · intro p hp
    simpa only [one_mul] using Submodule.mul_mem_mul one hp
  intro p hp
  obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  change X * (u + X*v) ∈ H K 2 * P
  rw [mul_add,← mul_assoc]
  exact Submodule.add_mem _ (Submodule.mul_mem_mul x hu) (Submodule.mul_mem_mul xx hv)

theorem finite_product (P Q : Submodule K K[X]) [FiniteDimensional K P] [FiniteDimensional K Q] :
    FiniteDimensional K (P * Q) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite K P)).mul
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K Q)))

theorem product_growth [IsAlgClosed K] (P : Submodule K K[X]) [FiniteDimensional K P]
    (nz : P ≠ ⊥) : finrank K P + 2 ≤ finrank K (H K 2 * P) := by
  let _ := finite_product (H K 2) P
  have lo := increase P (Submodule.one_le_finrank_iff.mpr nz)
  have hi := increase (extend P) (by omega)
  exact (by omega : finrank K P + 2 ≤ finrank K (extend (extend P))).trans
    (Submodule.finrank_mono (extend_twice P))

theorem factor [IsAlgClosed K] (P : Submodule K K[X]) (sub : P ≤ H K 5)
    (low : finrank K (H K 2 * P) ≤ 5) :
    ∃ g ∈ H K 3, g ≠ 0 ∧ ∀ h ∈ P, ∃ L ∈ H K 2, h = g * L := by
  let _ := Submodule.finiteDimensional_of_le sub
  suffices ∃ g ∈ H K 3, g ≠ 0 ∧ P ≤ piece g 2 by
    obtain ⟨g,hg,gn,le⟩ := this
    refine ⟨g,hg,gn,fun h hh => ?_⟩
    obtain ⟨L,hL,e⟩ := le hh
    exact ⟨L,hL,e.symm⟩
  by_cases z : P = ⊥
  · exact ⟨1,hom.mpr (by simp),one_ne_zero,z ▸ bot_le⟩
  have pos := Submodule.one_le_finrank_iff.mpr z
  have l := increase P pos
  have h := increase (extend P) (by omega)
  let _ := finite_product (H K 2) P
  have cap := (Submodule.finrank_mono (extend_twice P)).trans low
  by_cases big : finrank K (extend P) = 4
  · obtain ⟨g,hg,gn,le⟩ := minimal (extend P) (n:=3) (d:=3) big (by omega) (extend_mem sub)
    exact ⟨g,hg,gn,fun _ hp => shrink_piece (n:=2) gn ⟨le (le_extend hp),le (extend_x hp)⟩⟩
  by_cases two : finrank K P = 2
  · obtain ⟨q,hq,qn,le⟩ := minimal P (n:=1) (d:=4) two (by omega) sub
    obtain ⟨g,hg,gn,k⟩ := Small.Forms.split (n:=3) (m:=1) hq qn
    refine ⟨g,hg,gn,fun h hh => ?_⟩
    obtain ⟨s,hs,rfl⟩ := le hh
    change q*s ∈ piece g 2
    exact Small.Forms.combine (m:=1) (n:=1) (g:=g) (q:=q) (t:=s) k hs
  obtain ⟨p,hp,pn⟩ := P.ne_bot_iff.mp z
  obtain ⟨g,hg,gn,m⟩ := Small.Forms.split (n:=3) (m:=2) (sub hp) pn
  have eq : Submodule.span K {p} = P := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hp) ?_
    rw [finrank_span_singleton pn]
    omega
  exact ⟨g,hg,gn,eq.ge.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr m)⟩

theorem split [IsAlgClosed K] (g : K[X]) (hg : g ∈ H K 3) (gn : g ≠ 0) :
    ∃ a b c : K[X], a ∈ H K 1 ∧ b ∈ H K 1 ∧ c ∈ H K 1 ∧ g = a*b*c := by
  obtain ⟨q,hq,qn,c,hc,e⟩ := Small.Forms.split (n:=2) (m:=1) hg gn
  obtain ⟨a,ha,_,b,hb,k⟩ := Small.Forms.split (n:=1) (m:=1) hq qn
  exact ⟨a,b,c,ha,hb,hc,e.symm.trans (congrArg (fun z => z*c) k.symm)⟩

theorem pair_span {a b : K[X]} (ha : a ∈ H K 1) (hb : b ∈ H K 1) (an : a ≠ 0) :
    (∃ c : K, b = c • a) ∨ Submodule.span K {a,b} = H K 1 := by
  by_cases h : b ∈ Submodule.span K {a}
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact Or.inl ⟨c,hc.symm⟩
  right
  have eq : ({a,b} : Set K[X]) = {a} ∪ {b} := by ext x;simp [or_comm]
  rw [eq,Submodule.span_union]
  refine Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)) ?_
  change finrank K (H K 1) ≤ finrank K (plus (Submodule.span K {a}) b)
  rw [join_dim h,finrank_span_singleton an,Small.Forms.dim]

end
end Length39.Hankel
#print axioms Length39.Hankel.factor
#print axioms Length39.Hankel.split
#print axioms Length39.Hankel.pair_span
