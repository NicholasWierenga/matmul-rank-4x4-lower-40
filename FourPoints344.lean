module

public import FourResidual344
public import FourGlobal344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Chart
variable (c : Chart a η)

def Live (i : I) :=
  c.quad i = 0 ∧ ∃ g : coordinateHyperplane η, ∃ u, c.d g.val u i ≠ 0

theorem e_on {i : I} (hi : c.quad i = 0) (g : V K) (u : Three K) :
    c.e g u i = c.param i * c.d g u i := by
  rw [e_eq,d_eq,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
    mul_sub,← mul_assoc,← mul_assoc,c.times,c.times' i hi]

theorem separate {i j : I} (hi : c.Live i) (hj : c.Live j) (ne : c.param i ≠ c.param j) :
    ∃ x ∈ delta a η, x i ≠ 0 ∧ x j = 0 := by
  obtain ⟨g,u,hn⟩ := hi.2
  obtain ⟨d,e⟩ := c.residual g u
  refine ⟨_,(delta a η).sub_mem e ((delta a η).smul_mem (c.param j) d),?_,?_⟩
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,c.e_on hi.1,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr ne) hn
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,c.e_on hj.1,sub_self]

theorem kernel_line {i : I} (hi : c.Live i) :
    finrank K ((LinearMap.proj i).domRestrict (delta a η)).ker = 1 := by
  obtain ⟨g,u,hn⟩ := hi.2
  let f := (LinearMap.proj i).domRestrict (delta a η)
  have nz : f ≠ 0 := fun h => hn (DFunLike.congr_fun h ⟨_,(c.residual g u).1⟩)
  have d := Five.hyperplane_dim f nz
  rw [c.sizes.1] at d
  exact Nat.add_right_cancel d

theorem proportional {i j : I} (hi : c.Live i) (hj : c.Live j) (eq : c.param i = c.param j) :
    ∃ t : K, ∀ x ∈ delta a η, x i = t * x j := by
  let f (p : I) := (LinearMap.proj p).domRestrict (delta a η)
  obtain ⟨g,u,ne⟩ := c.distinct (c.param i)
  obtain ⟨d,e⟩ := c.residual g u
  let z : delta a η := ⟨_,(delta a η).sub_mem e ((delta a η).smul_mem (c.param i) d)⟩
  have zn : z ≠ 0 := fun h => ne (sub_eq_zero.mp (congrArg Subtype.val h))
  have line (p : I) (hp : c.Live p) (he : c.param i = c.param p) :
      Submodule.span K {z} = (f p).ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change c.e g.val u p - c.param i * c.d g.val u p = 0
      rw [he,c.e_on hp.1,sub_self]
    rw [finrank_span_singleton zn]
    exact (c.kernel_line hp).le
  have same : (f i).ker = (f j).ker := (line i hi rfl).symm.trans (line j hj eq)
  obtain ⟨g',u',ne'⟩ := hj.2
  let w : delta a η := ⟨_,(c.residual g' u').1⟩
  have wn : w.val j ≠ 0 := ne'
  refine ⟨w.val i / w.val j,?_⟩
  intro x hx
  have mem : w.val j • (⟨x,hx⟩ : delta a η) - x j • w ∈ (f i).ker := by
    rw [same]
    change w.val j * x j - x j * w.val j = 0
    rw [mul_comm,sub_self]
  change w.val j * x i - x j * w.val i = 0 at mem
  rw [div_mul_eq_mul_div,eq_div_iff wn,mul_comm,mul_comm (w.val i),sub_eq_zero.mp mem]

theorem recover {i j : I} (hi : c.Live i) (hj : c.Live j) (ne : c.param i ≠ c.param j)
    (w : I → K) (hw : w ∈ delta a η) (x : w i = 0) (y : w j = 0) : w = 0 := by
  obtain ⟨v,hv,vn,zero⟩ := c.separate hi hj ne
  let f := (LinearMap.proj j).domRestrict (delta a η)
  let z : delta a η := ⟨v,hv⟩
  have zn : z ≠ 0 := fun h => vn (congrFun (congrArg Subtype.val h) i)
  have eq : Submodule.span K {z} = f.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr zero
    rw [finrank_span_singleton zn]
    exact (c.kernel_line hj).le
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (eq.ge
    (show (⟨w,hw⟩ : delta a η) ∈ f.ker from y))
  have e : r * v i = w i := congrFun (congrArg Subtype.val hr) i
  rw [x] at e
  rw [(mul_eq_zero.mp e).resolve_right vn,zero_smul] at hr
  exact congrArg Subtype.val hr.symm

def Matching (d e : I → K) :=
  d ∈ delta a η ∧ e ∈ delta a η ∧ ∀ i, c.quad i = 0 → e i = c.param i * d i

theorem matching (g : coordinateHyperplane η) (u : Three K) :
    c.Matching (c.d g.val u) (c.e g.val u) :=
  ⟨(c.residual g u).1,(c.residual g u).2,fun _ h => c.e_on h _ _⟩

theorem rigid {i j k : I} (hi : c.Live i) (hj : c.Live j) (hk : c.Live k)
    (ij : c.param i ≠ c.param j) (ik : c.param i ≠ c.param k) (jk : c.param j ≠ c.param k)
    {d e : I → K} (mat : c.Matching d e) (zero : d i = 0) :
    d = 0 ∧ e = 0 := by
  obtain ⟨hd,he,h⟩ := mat
  have eq : e = c.param j • d := by
    apply sub_eq_zero.mp
    apply c.recover hi hj ij _ ((delta a η).sub_mem he ((delta a η).smul_mem _ hd))
    · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h i hi.1,zero,mul_zero,mul_zero,sub_self]
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h j hj.1,sub_self]
  have y := h k hk.1
  rw [eq,Pi.smul_apply,smul_eq_mul,← sub_eq_zero,← sub_mul] at y
  have d0 := c.recover hi hk ik _ hd zero ((mul_eq_zero.mp y).resolve_left (sub_ne_zero.mpr jk))
  exact ⟨d0,by rw [eq,d0,smul_zero]⟩

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.rigid

