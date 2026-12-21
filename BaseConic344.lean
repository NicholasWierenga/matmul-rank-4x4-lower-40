module

public import SixComm344
public import ConicRead344
public import AvoidSix344

@[expose] public section

/-! The reference evaluation can be chosen as the leading square
of a conic chart, with every label finite. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
local instance : AddCommGroup (Rank344.H a η) :=
  Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _

open Two

theorem Pair_shift (g : Pair a η (D a η)) (c : K) :
    ∃ h : Pair a η (D a η), h.t = g.t.shift c := by
  let d := g.l + c • g.r
  have dn : d ≠ 0 := by
    intro e
    by_cases cn : c = 0
    · exact g.ln (by simpa [d,cn] using e)
    apply g.out
    apply (Submodule.smul_mem_iff _ cn).mp
    rw [eq_neg_of_add_eq_zero_right e]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  have rn : g.r ∉ Submodule.span K {d} := by
    intro hr
    have rn : g.r ≠ 0 := fun h => g.out (by rw [h];exact Submodule.zero_mem _)
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
      (by rw [finrank_span_singleton dn,finrank_span_singleton rn])
    have lh : g.l ∈ Submodule.span K {g.r} := by
      rw [eq]
      have mem := Submodule.sub_mem _ (Submodule.mem_span_singleton_self d)
        (Submodule.smul_mem _ c hr)
      rwa [show d - c • g.r = g.l by unfold d;abel] at mem
    exact g.out (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr lh)
      (by rw [finrank_span_singleton rn,finrank_span_singleton g.ln]) |>.ge
      <| Submodule.mem_span_singleton_self _)
  refine ⟨⟨g.t.shift c,d,g.r,dn,rn,?_,?_⟩,rfl⟩
  · simp only [Triple.shift,d,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,
      add_mul,mul_add,smul_mul_assoc,mul_smul_comm,g.step,g.next]
    module
  simp only [Triple.shift,d,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,g.next]

structure Chart (a : Rect K I) (η : V K) extends Model a η where
  g : Pair a η (D a η)
  base : e = g.t.p
  live : ∀ i, rectWord a η g.t.p i ≠ 0

theorem rebase [IsAlgClosed K] (m : Model a η) (v : Three K)
    (inj : Function.Injective (m.action v)) :
    ∃ n : Model a η, n.e = v := by
  have bij : Function.Bijective (evalH a η v) := by
    have eq : evalH a η v = (m.action v).comp m.atBase.toLinearMap :=
      LinearMap.ext fun x => (m.act _ _ x.property).symm
    rw [eq]
    exact (show Function.Bijective (m.action v) from
      ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).comp m.atBase.bijective
  have vn : v ≠ 0 := by
    intro h
    obtain ⟨x,xn⟩ := exists_ne (0 : V K)
    apply xn
    apply inj
    rw [h,map_zero]
    rfl
  have d := (normalizedRead a η v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto_of_eval m.frame v bij.2),finrank_top,
    show finrank K (V K) = 4 by simp [V]] at d
  have lo := (width m.frame).1
  have small : finrank K (normalizedRead a η v).ker ≤ 1 := by omega
  rw [normalized_kernel,response_kernel] at small
  exact ⟨⟨m.frame,v,⟨vn,small⟩,bij⟩,rfl⟩

theorem chart [IsAlgClosed K] [CharZero K] (r : Frame a η) : Nonempty (Chart a η) := by
  obtain ⟨m⟩ := model r
  have crit : Critical (M a η) (D a η) := by
    refine ⟨r.nz,?_⟩
    change finrank K (E a η) + 1 = _
    rw [r.he,sizeM _ _ r.n.nonzero,r.hd]
  obtain ⟨g⟩ := pair r.n crit r.hd
  have fn (i) : labelForm a η i ≠ 0 := by
    intro e
    have h := label_dim r.n i
    rw [e,LinearMap.ker_zero,finrank_top,show finrank K (Three K) = 3 by simp [Three]] at h
    omega
  have finite := g.t.avoid_singular m.action m.e m.one m.act_swap
  obtain ⟨c,hc⟩ := (finite.union
    (Set.finite_iUnion (fun i => g.t.avoid _ (fn i)))).exists_notMem
  have inj : Function.Injective (m.action (g.t.shift c).p) :=
    by_contra fun h => hc (Or.inl h)
  obtain ⟨n,eq⟩ := rebase m _ inj
  obtain ⟨h,he⟩ := Pair_shift g c
  refine ⟨n,h,?_,?_⟩
  · rw [eq,he]
  intro i
  rw [he,← label_eval]
  exact fun z => hc (Or.inr (Set.mem_iUnion.mpr ⟨i,z⟩))

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.chart
