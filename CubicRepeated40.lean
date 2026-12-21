module

public import CubicRoots40

@[expose] public section

/-! A triple root supplies an independent contraction even if
there is no disjoint quadratic divisor. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}


omit [Fintype I] in
theorem root_pair [IsAlgClosed K] (s : K) (dg : g.natDegree = 5) (gs : eval s g = 0) :
    (∃ p : K[X], p ∣ g ∧ p.natDegree = 2 ∧ eval s p ≠ 0) ∨ (X-C s)^3 ∣ g := by
  have away (h : K[X]) (hh : h ∣ g) (d : 3 ≤ h.natDegree) (ne : eval s h ≠ 0) :
      ∃ p : K[X], p ∣ g ∧ p.natDegree = 2 ∧ eval s p ≠ 0 := by
    have hn : h ≠ 0 := fun e => ne (by rw [e,eval_zero])
    obtain ⟨p,hp,pn,r,hr,e⟩ := Forms.split (n:=2) (m:=h.natDegree-2)
      (hom.mpr (by omega : h.natDegree ≤ 2+(h.natDegree-2))) hn
    change p*r = h at e
    have rn : r ≠ 0 := fun z => hn (e.symm.trans (by rw [z,mul_zero]))
    have num := natDegree_mul pn rn
    rw [e] at num
    have dr := hom.mp hr
    have dp := hom.mp hp
    exact ⟨p,dvd_trans ⟨r,e.symm⟩ hh,by omega,
      fun z => ne (by rw [← e,eval_mul,z,zero_mul])⟩
  have gn : g ≠ 0 := fun e => by rw [e,natDegree_zero] at dg;contradiction
  obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr (show IsRoot g s from gs)
  have bn : b ≠ 0 := fun e => gn (by rw [hb,e,mul_zero])
  have db := natDegree_mul (X_sub_C_ne_zero s) bn
  rw [← hb,natDegree_X_sub_C,dg] at db
  by_cases bs : eval s b = 0
  · obtain ⟨c,hc⟩ := dvd_iff_isRoot.mpr (show IsRoot b s from bs)
    have cn : c ≠ 0 := fun e => bn (by rw [hc,e,mul_zero])
    have dc := natDegree_mul (X_sub_C_ne_zero s) cn
    rw [← hc,natDegree_X_sub_C] at dc
    by_cases cs : eval s c = 0
    · obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show IsRoot c s from cs)
      exact Or.inr ⟨u,by rw [hb,hc,hu];ring⟩
    exact Or.inl (away c (dvd_trans ⟨_,hc.trans (mul_comm _ _)⟩
      ⟨_,hb.trans (mul_comm _ _)⟩) (by omega) cs)
  exact Or.inl (away b ⟨_,hb.trans (mul_comm _ _)⟩ (by omega) bs)

namespace Model5
variable [IsAlgClosed K] (A : Model5 a η S g q)
include A

theorem not_square {s : K} (dg : (X-C s)^3 ∣ g) : ¬(X-C s)^2 ∣ q := by
  rintro ⟨x,hx⟩
  obtain ⟨p,hp⟩ := dvd_trans (pow_dvd_pow (X-C s) (by decide : 2 ≤ 3)) dg
  have pn : p ≠ 0 := fun e => A.mon.ne_zero (by rw [hp,e,mul_zero])
  have deg := natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero s)) pn
  rw [← hp,natDegree_pow,natDegree_X_sub_C,A.deg] at deg
  exact A.faithful (hom.mpr (by omega)) pn ⟨x,by rw [hp,hx];ring⟩

theorem shifted {s : K} (dg : (X-C s)^3 ∣ g) :
    A.model.L ((X-C s)^2) ∉ (piece ((X-C s)^3) 4).map A.model.L := by
  let r := X-C s
  have dr : r.natDegree = 1 := natDegree_X_sub_C _
  have rn : r ≠ 0 := X_sub_C_ne_zero _
  rintro ⟨_,⟨x,hx,rfl⟩,he⟩
  change A.model.L (r^3*x) = A.model.L (r^2) at he
  have mem : r^2-r^3*x ∈ A.U := by
    refine ⟨LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self]),?_⟩
    exact (H K 7).sub_mem (hom.mpr (by rw [natDegree_pow,dr];decide))
      (Forms.mul (m:=4) (n:=3) (hom.mpr (by rw [natDegree_pow,dr])) hx)
  obtain ⟨_,⟨y,_,rfl⟩,z,hz,e⟩ := Submodule.mem_sup.mp (A.only.le mem)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  change g*y + c • q = r^2-r^3*x at e
  obtain ⟨a,ha⟩ := dg
  change g = r^3*a at ha
  by_cases cn : c = 0
  · rw [ha,cn,zero_smul,add_zero] at e
    have h : r*(a*y+x) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 rn)
      linear_combination e
    have zero := congrArg (eval s) h
    simp [r] at zero
  apply A.not_square (s:=s) (show r^3 ∣ g from ⟨a,ha⟩)
  refine ⟨C c⁻¹ * (1-r*x-r*a*y),?_⟩
  rw [ha,← C_mul'] at e
  have h : C c*q = r^2*(1-r*x-r*a*y) := by linear_combination e
  rw [← mul_assoc,mul_comm (r^2),mul_assoc,← h,← mul_assoc,← map_mul,inv_mul_cancel₀ cn,map_one,one_mul]


theorem reading {s : K} (dg : (X-C s)^3 ∣ g) :
    ∃ y : V K, ∀ h ∈ H K 4,
      y ⬝ᵥ A.model.L ((X-C s)^3*h) = 0 ∧
      y ⬝ᵥ A.model.L ((X-C s)^2*h) = eval s h := by
  let r := X-C s
  let M := A.model.L
  let B := (piece (r^3) 4).map M
  obtain ⟨ℓ,hn,kill⟩ := Submodule.exists_le_ker_of_notMem (A.shifted dg)
  let F := (ℓ (M (r^2)))⁻¹ • ℓ
  let y := (dotProductEquiv K (Fin 4)).symm F
  have e (x) : y ⬝ᵥ x = F x := DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply F) x
  have zero (p : K[X]) (hp : p ∈ H K 4) : F (M (r^3*p)) = 0 := by
    have z : ℓ (M (r^3*p)) = 0 := kill ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact (congrArg (fun t => (ℓ (M (r^2)))⁻¹ * t) z).trans (mul_zero _)
  have one : F (M (r^2)) = 1 := inv_mul_cancel₀ hn
  refine ⟨y,?_⟩
  intro h hh
  refine ⟨(e _).trans (zero h hh),?_⟩
  let p := h /ₘ r
  have small : p ∈ H K 4 := hom.mpr (by
    unfold p r
    rw [natDegree_divByMonic _ (monic_X_sub_C _)]
    exact (Nat.sub_le _ _).trans (hom.mp hh))
  have eq : r^2*h = (eval s h) • (r^2) + r^3*p := by
    have z := modByMonic_add_div h (X-C s)
    rw [modByMonic_X_sub_C_eq_C_eval] at z
    change C (eval s h) + r*p = h at z
    rw [← C_mul']
    linear_combination -r^2*z
  rw [e]
  change F (M (r^2*h)) = _
  rw [eq,map_add,map_smul,map_add,map_smul,one,zero p small,smul_eq_mul,mul_one,add_zero]


theorem inside {s : K} (dg : (X-C s)^3 ∣ g)
    {x : V K} (xn : x ≠ 0)
    (fe : ∀ u, f ⬝ᵥ u = eval s (A.cubics u))
    (xe : ∀ z ∈ H K 7, x ⬝ᵥ A.model.L z = eval s z) :
    3 ≤ finrank K ((active a η).map (pick f)) := by
  obtain ⟨y,read⟩ := A.reading dg
  let r := X-C s
  have dr : r.natDegree = 1 := natDegree_X_sub_C _
  have rn : r ≠ 0 := X_sub_C_ne_zero _
  obtain ⟨u,hu⟩ := A.argument (r^3) (hom.mpr (by rw [natDegree_pow,dr]))
  obtain ⟨v,hv⟩ := A.argument (r^2) (hom.mpr (by rw [natDegree_pow,dr];decide))
  have un : u ≠ 0 := fun e => (pow_ne_zero 3 rn) (hu.symm.trans (by rw [e,map_zero]))
  let b := A.oneVec
  have good : Permitted (Rank344.Phys a η) (swap u b x - swap u v y) := by
    constructor
    · intro Z hZ
      have H (M : M4 K) (hM : M ∈ Rank344.Phys a η) :
          x ⬝ᵥ (b ᵥ* M) = y ⬝ᵥ (v ᵥ* M) ∧ x ⬝ᵥ (u ᵥ* M) = 0 ∧ y ⬝ᵥ (u ᵥ* M) = 0 := by
        obtain ⟨w,hw⟩ := A.model.C.surjective ⟨M,hM⟩
        rw [← show (A.model.C w).val = M from congrArg Subtype.val hw,
          A.model.read,A.model.read,A.model.read]
        change x ⬝ᵥ A.model.L (A.cubics A.oneVec * w.val) =
          y ⬝ᵥ A.model.L (A.cubics v * w.val) ∧ x ⬝ᵥ A.model.L (A.cubics u * w.val) = 0 ∧
          y ⬝ᵥ A.model.L (A.cubics u*w.val) = 0
        rw [A.one,one_mul,hu,hv,xe _ (mono (by decide : 4 ≤ 7) w.property),
          xe _ (Forms.mul (n:=3) (m:=4) (hom.mpr (by rw [natDegree_pow,dr])) w.property)]
        exact ⟨(read _ w.property).2.symm,by simp [r],(read _ w.property).1⟩
      rw [LinearMap.sub_apply,swap_val,swap_val,(H _ (hZ u)).1,(H _ (hZ b)).2.1,
        (H _ (hZ v)).2.2,sub_self]
    intro Z hZ
    rw [LinearMap.sub_apply,swap_val,swap_val,hZ b u,hZ v u,sub_self,sub_self,sub_self]
  apply supply A.base.win.prep xn un
  intro h
  refine ⟨_,Submodule.neg_mem _ (seen_active good h),?_⟩
  have wh : seen a η h (swap u b x - swap u v y) =
      pulse a η u b x h.val - pulse a η u v y h.val := by rw [← seen_swap,← seen_swap];rfl
  change -(seen a η h (swap u b x - swap u v y) f) = _
  rw [wh,LinearMap.sub_apply]
  change -(edge a η u b (col a x h.val) f - edge a η u v (col a y h.val) f) = _
  have fu : u ⬝ᵥ f = 0 := by rw [dotProduct_comm,fe,hu];simp [r]
  have fv : v ⬝ᵥ f = 0 := by rw [dotProduct_comm,fe,hv];simp [r]
  have fb : b ⬝ᵥ f = 1 := by rw [dotProduct_comm,fe,show b = A.oneVec from rfl,A.one,eval_one]
  rw [edge_val,edge_val,fu,fv,fb,zero_smul,zero_smul,zero_smul,one_smul,sub_zero,
    sub_zero,zero_sub,neg_neg]

theorem no_shared_root (s : K) (gs : eval s g = 0) (qs : eval s q = 0) : False := by
  obtain ⟨f,x,fn,xn,fe,xe⟩ := A.root_read s gs qs
  have low := A.root_small s fn xn fe xe
  rcases root_pair s A.deg gs with ⟨p,dv,hp,ne⟩|dg
  · have high := A.off_pair s hp dv ne fe
    omega
  have high := A.inside dg xn fe xe
  omega

end Model5

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Model5.no_shared_root
