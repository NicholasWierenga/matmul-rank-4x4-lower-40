module

public import SimpleAxis40

@[expose] public section

/-! Three diagonal row readings cannot persist on the generic chart.
The derivative of a missing off-diagonal entry forces a second
relation among the other entries. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
variable {K : Type*} [Field K] {H : Type*} [AddCommGroup H] [Module K H]
variable {T : H →ₗ[K] End K (V K)} {f : V K}
structure Triplet (T : H →ₗ[K] End K (V K)) (f : V K) where
  fn : f ≠ 0
  v : Fin 3 → V K
  h : Fin 3 → H
  b : Fin 3 → V K
  α : H ≃ₗ[K] P3 K
  l : V K →ₗ[K] P3 K
  fv : ∀ i, f ⬝ᵥ v i = 0
  lv : ∀ i j, l (v i) j = if j = i then 1 else 0
  ah : ∀ i j, α (h i) j = if j = i then 1 else 0
  eq : ∀ i g x, f ⬝ᵥ x = 0 → b i ⬝ᵥ T g x = α g i * l x i

namespace Triplet
variable (D : Triplet T f) {i j k : Fin 3}


theorem v_ne (i : Fin 3) : D.v i ≠ 0 := by
  intro z
  have h := D.lv i i
  rw [z,map_zero,Pi.zero_apply,ite_eq_left rfl] at h
  exact zero_ne_one h

theorem h_ne (i : Fin 3) : D.h i ≠ 0 := by
  intro z
  have h := D.ah i i
  rw [z,map_zero,Pi.zero_apply,ite_eq_left rfl] at h
  exact zero_ne_one h

theorem h_split (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (g : H) :
    g = D.α g i • D.h i + D.α g j • D.h j + D.α g k • D.h k := by
  apply D.α.injective
  funext t
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D.ah]
  have cases : t = i ∨ t = j ∨ t = k := by omega
  rcases cases with c|c|c <;> subst t <;> simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]

theorem l_inj : Function.Injective (D.l.domRestrict (coordinateHyperplane f)) := by
  have onto : Function.Surjective (D.l.domRestrict (coordinateHyperplane f)) := by
    intro z
    let v : Fin 3 → coordinateHyperplane f := fun r => ⟨D.v r,D.fv r⟩
    refine ⟨∑ i, z i • v i,?_⟩
    funext t
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ i, z i * D.l (D.v i) t) = z t
    simp [D.lv]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [show finrank K (P3 K) = 3 by simp [P3]]
    exact Nat.add_right_cancel (hyper_dim _ D.fn))).mpr onto

theorem v_split (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : V K) (hx : f ⬝ᵥ x = 0) :
    x = D.l x i • D.v i + D.l x j • D.v j + D.l x k • D.v k := by
  let w := D.l x i • D.v i + D.l x j • D.v j + D.l x k • D.v k
  have mem : f ⬝ᵥ w = 0 := by simp [w,dotProduct_add,dotProduct_smul,D.fv]
  suffices he : D.l x = D.l w from
    congrArg Subtype.val (show (⟨x,hx⟩ : coordinateHyperplane f) = ⟨w,mem⟩ from D.l_inj he)
  funext t
  simp only [w,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D.lv]
  have cases : t = i ∨ t = j ∨ t = k := by omega
  rcases cases with c|c|c <;> subst t <;> simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]

def readAll : V K →ₗ[K] P3 K := LinearMap.pi fun i => dotProductBilin K K (D.b i)

theorem diag (i t : Fin 3) :
    D.readAll (T (D.h i) (D.v i)) t = if t = i then 1 else 0 := by
  change D.b t ⬝ᵥ T (D.h i) (D.v i) = _
  rw [D.eq _ _ _ (D.fv i),D.ah,D.lv]
  split <;> simp

theorem off (jk : j ≠ k) : T (D.h j) (D.v k) ∈ D.readAll.ker := by
  apply LinearMap.mem_ker.mpr
  funext t
  change D.b t ⬝ᵥ T (D.h j) (D.v k) = 0
  rw [D.eq _ _ _ (D.fv k),D.ah,D.lv]
  by_cases h : t = j
  · simp [h,jk]
  simp [h]

theorem one : finrank K D.readAll.ker = 1 := by
  have onto : Function.Surjective D.readAll := by
    intro z
    refine ⟨∑ i, z i • T (D.h i) (D.v i),?_⟩
    funext t
    simp [map_sum,Finset.sum_apply,D.diag]
  have c := D.readAll.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V],
    show finrank K (P3 K) = 3 by simp [P3]] at c
  omega

theorem line_inj {w : V K} {x : V K} (hx : x ∈ D.readAll.ker) (nz : w ⬝ᵥ x ≠ 0)
    {y : V K} (hy : y ∈ D.readAll.ker) (van : w ⬝ᵥ y = 0) : y = 0 := by
  have xn : x ≠ 0 := fun z => nz (by rw [z,dotProduct_zero])
  have span : Submodule.span K {x} = D.readAll.ker :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      (by rw [D.one,finrank_span_singleton xn])
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (span.ge hy)
  rw [dotProduct_smul,smul_eq_mul] at van
  rw [(mul_eq_zero.mp van).resolve_right nz,zero_smul]

variable [FiniteDimensional K H] [CharZero K] [IsAlgClosed K]

omit [FiniteDimensional K H] [CharZero K] [IsAlgClosed K] in
theorem diag_ne (i : Fin 3) : T (D.h i) (D.v i) ≠ 0 := by
  intro z
  have h := D.diag i i
  rw [z,map_zero,Pi.zero_apply,ite_eq_left rfl] at h
  exact zero_ne_one h

omit [FiniteDimensional K H] [CharZero K] [IsAlgClosed K] in
theorem first_ne (P : Physical T) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (zero : T (D.h k) (D.v j) = 0) : T (D.h i) (D.v j) ≠ 0 := by
  intro z
  have sub : (T.flip (D.v j)).range ≤ Submodule.span K {T (D.h j) (D.v j)} := by
    rintro _ ⟨a,rfl⟩
    change T a (D.v j) ∈ _
    rw [D.h_split ij ik jk a,map_add,map_add,map_smul,map_smul,map_smul,
      LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,z,zero,smul_zero,smul_zero,zero_add,add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have bad := (P.high (D.v j) (D.v_ne j)).trans (Submodule.finrank_mono sub)
  exact (show ¬(2:ℕ) ≤ 1 by decide) (bad.trans (finrank_span_singleton (D.diag_ne j) |>.le))

theorem last_ne (P : Physical T) (gen : Typical T f)
    (rank : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (zero : T (D.h k) (D.v j) = 0) : T (D.h k) (D.v i) ≠ 0 := by
  intro z
  have sub : (restrict f (T (D.h k))).range ≤ Submodule.span K {T (D.h k) (D.v k)} := by
    rintro _ ⟨x,rfl⟩
    change T (D.h k) x.val ∈ _
    rw [D.v_split ij ik jk x.val x.property,map_add,map_add,map_smul,map_smul,map_smul,
      z,zero,smul_zero,smul_zero,zero_add,zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have bad := (P.preserve_two gen.free (rank _ (D.h_ne k))).trans (Submodule.finrank_mono sub)
  exact (show ¬(2:ℕ) ≤ 1 by decide) (bad.trans (finrank_span_singleton (D.diag_ne k) |>.le))

omit [FiniteDimensional K H] [CharZero K] [IsAlgClosed K] in
theorem factors (ij : i ≠ j) (r : V K) (hr : f ⬝ᵥ r = 1) (x : V K) :
    D.b i ⬝ᵥ T (D.h j) x = (f ⬝ᵥ x) * (D.b i ⬝ᵥ T (D.h j) r) := by
  have z := D.eq i (D.h j) (x-(f ⬝ᵥ x) • r)
    (by rw [dotProduct_sub,dotProduct_smul,hr,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    D.ah,ite_eq_right ij,zero_mul] at z
  exact sub_eq_zero.mp z

omit [FiniteDimensional K H] [IsAlgClosed K] in
theorem tangent_v (δ : Derivation ℚ K K) (s : Fin 3) :
    f ⬝ᵥ (δ ∘ D.v s) = - ((δ ∘ f) ⬝ᵥ D.v s) := by
  have z := congrArg δ (D.fv s)
  rw [diff_dot,map_zero] at z
  exact eq_neg_of_add_eq_zero_right z

omit [FiniteDimensional K H] [IsAlgClosed K] in
theorem tangent_pair (δ : Derivation ℚ K K) (i : Fin 3) (jk : j ≠ k) (p : H)
    (der : ∀ x, δ ∘ T (D.h j) x = T p x + T (D.h j) (δ ∘ x)) :
    (δ ∘ D.b i) ⬝ᵥ T (D.h j) (D.v k) +
      (D.b i ⬝ᵥ T p (D.v k) + D.b i ⬝ᵥ T (D.h j) (δ ∘ D.v k)) = 0 := by
  have z : D.b i ⬝ᵥ T (D.h j) (D.v k) = 0 :=
    congrFun (LinearMap.mem_ker.mp (D.off jk)) i
  have hit := congrArg δ z
  rwa [diff_dot,der,dotProduct_add,map_zero] at hit

omit [FiniteDimensional K H] [IsAlgClosed K] in
theorem off_tangent (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r : V K) (hr : f ⬝ᵥ r = 1) (δ : Derivation ℚ K K) (p : H)
    (der : ∀ x, δ ∘ T (D.h j) x = T p x + T (D.h j) (δ ∘ x)) :
    (δ ∘ D.b i) ⬝ᵥ T (D.h j) (D.v k) =
      ((δ ∘ f) ⬝ᵥ D.v k) * (D.b i ⬝ᵥ T (D.h j) r) := by
  have hit := D.tangent_pair δ i jk p der
  rw [D.eq _ _ _ (D.fv k),D.lv,ite_eq_right ik,mul_zero,zero_add,D.factors ij r hr,
    D.tangent_v δ k,neg_mul,← sub_eq_add_neg] at hit
  exact sub_eq_zero.mp hit

omit [IsAlgClosed K] in
theorem choose_derivative (gen : Typical T f) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (r : V K) (hr : f ⬝ᵥ r = 1) (bad : D.b i ⬝ᵥ T (D.h j) r ≠ 0) :
    ∃ δ : Derivation ℚ K K, (∀ c ∈ coefficients T, δ c = 0) ∧
      f ⬝ᵥ (δ ∘ D.v i) = 0 ∧ f ⬝ᵥ (δ ∘ D.v j) = 0 ∧
      (δ ∘ D.b i) ⬝ᵥ T (D.h j) (D.v k) ≠ 0 ∧ T (D.h k) (D.v j) = 0 := by
  obtain ⟨q,hq⟩ := (dotProductEquiv K (Fin 4)).surjective ((LinearMap.proj k).comp D.l)
  obtain ⟨δ,hd,df⟩ := gen.free q
  have read (s : Fin 3) : (δ ∘ f) ⬝ᵥ D.v s = if k = s then 1 else 0 := by
    rw [show δ ∘ f = q from funext df]
    exact (DFunLike.congr_fun hq (D.v s)).trans (D.lv s k)
  obtain ⟨p,hp⟩ := motion (D.h j) hd
  obtain ⟨t,ht⟩ := motion (D.h k) hd
  have nz : (δ ∘ D.b i) ⬝ᵥ T (D.h j) (D.v k) ≠ 0 := by
    rw [D.off_tangent ij ik jk r hr δ p hp,read,ite_eq_left rfl,one_mul]
    exact bad
  refine ⟨δ,hd,?_,?_,nz,D.line_inj (D.off jk) nz (D.off jk.symm) ?_⟩
  · rw [D.tangent_v,read,ite_eq_right ik.symm,neg_zero]
  · rw [D.tangent_v,read,ite_eq_right jk.symm,neg_zero]
  rw [D.off_tangent ik ij jk.symm r hr δ t ht,read,ite_eq_right jk.symm,zero_mul]

omit [FiniteDimensional K H] [IsAlgClosed K] in
theorem zero_tangent (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (δ : Derivation ℚ K K) (fi : f ⬝ᵥ (δ ∘ D.v i) = 0) (fj : f ⬝ᵥ (δ ∘ D.v j) = 0)
    (z : T (D.h k) (D.v j) = 0) (p s : H)
    (hp : ∀ x, δ ∘ T (D.h k) x = T p x + T (D.h k) (δ ∘ x))
    (hs : ∀ x, δ ∘ T (D.h i) x = T s x + T (D.h i) (δ ∘ x)) :
    (δ ∘ D.b i) ⬝ᵥ T (D.h k) (D.v i) = 0 ∨
    (δ ∘ D.b i) ⬝ᵥ T (D.h i) (D.v j) = 0 := by
  have dp : T p (D.v j) + T (D.h k) (δ ∘ D.v j) = 0 := by
    rw [← hp,z]
    funext a
    exact map_zero δ
  have pj : D.α p j = 0 := by
    have hit := congrArg (fun u => D.b j ⬝ᵥ u) dp
    rw [dotProduct_add,D.eq _ _ _ (D.fv j),D.eq _ _ _ fj,
      D.lv,D.ah,ite_eq_left rfl,ite_eq_right jk,zero_mul,mul_one,add_zero,dotProduct_zero] at hit
    exact hit
  have vk : D.l (δ ∘ D.v j) k = 0 := by
    have hit := congrArg (fun u => D.b k ⬝ᵥ u) dp
    rw [dotProduct_add,D.eq _ _ _ (D.fv j),D.eq _ _ _ fj,
      D.lv,D.ah,ite_eq_right jk.symm,ite_eq_left rfl,mul_zero,one_mul,zero_add,dotProduct_zero] at hit
    exact hit
  have pi := D.tangent_pair δ i ik.symm p hp
  rw [D.eq _ _ _ (D.fv i),D.eq _ _ _ fi,D.lv,D.ah,ite_eq_left rfl,ite_eq_right ik,
    mul_one,zero_mul,add_zero] at pi
  have vi := D.tangent_pair δ i ij s hs
  rw [D.eq _ _ _ (D.fv j),D.eq _ _ _ fj,D.lv,D.ah,ite_eq_right ij,ite_eq_left rfl,
    mul_zero,one_mul,zero_add] at vi

  have left : T p (D.v j) = D.α p i • T (D.h i) (D.v j) := by
    conv_lhs => rw [D.h_split ij ik jk p]
    rw [pj,zero_smul,add_zero,map_add,map_smul,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,z,smul_zero,add_zero]
  have right : T (D.h k) (δ ∘ D.v j) = D.l (δ ∘ D.v j) i • T (D.h k) (D.v i) := by
    conv_lhs => rw [D.v_split ij ik jk _ fj]
    rw [vk,zero_smul,add_zero,map_add,map_smul,map_smul,z,smul_zero,add_zero]
  rw [left,right] at dp
  let w := δ ∘ D.b i
  have hit := congrArg (fun u => w ⬝ᵥ u) dp
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    eq_neg_of_add_eq_zero_right pi,eq_neg_of_add_eq_zero_right vi,dotProduct_zero] at hit
  change -(w ⬝ᵥ T (D.h k) (D.v i)) * (w ⬝ᵥ T (D.h i) (D.v j)) +
    -(w ⬝ᵥ T (D.h i) (D.v j)) * (w ⬝ᵥ T (D.h k) (D.v i)) = 0 at hit
  rw [neg_mul,neg_mul,mul_comm (w ⬝ᵥ T (D.h i) (D.v j)),← two_mul] at hit
  exact mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp hit).resolve_left two_ne_zero))

theorem entry_vanish (P : Physical T) (gen : Typical T f)
    (rank : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range) (ij : i ≠ j) (x : V K) :
    D.b i ⬝ᵥ T (D.h j) x = 0 := by
  have ex : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  obtain ⟨k,ik,jk⟩ := ex
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ D.fn
  rw [dotProduct_comm] at hr
  rw [D.factors ij r hr]
  by_cases z : D.b i ⬝ᵥ T (D.h j) r = 0
  · rw [z,mul_zero]
  obtain ⟨δ,hd,fi,fj,hit,zero⟩ := D.choose_derivative gen ij ik jk r hr z
  obtain ⟨p,hp⟩ := motion (D.h k) hd
  obtain ⟨s,hs⟩ := motion (D.h i) hd
  exfalso
  rcases D.zero_tangent ij ik jk δ fi fj zero p s hp hs with a|a
  · exact D.last_ne P gen rank ij ik jk zero (D.line_inj (D.off jk) hit (D.off ik.symm) a)
  exact D.first_ne P ij ik jk zero (D.line_inj (D.off jk) hit (D.off ij) a)

include D in
theorem excludes (P : Physical T) (gen : Typical T f)
    (rank : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range) : False := by
  let M : V K →ₗ[K] P3 K :=
    LinearMap.pi fun t => (dotProductBilin K K (D.b t)).comp (T (D.h t))
  have nz : M.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [V,P3])
  obtain ⟨x,hx,xn⟩ := M.ker.ne_bot_iff.mp nz
  have kill (i j : Fin 3) : D.b i ⬝ᵥ T (D.h j) x = 0 := by
    by_cases h : i = j
    · subst j
      exact congrFun (LinearMap.mem_ker.mp hx) i
    exact D.entry_vanish P gen rank h x

  have sub : (T.flip x).range ≤ D.readAll.ker := by
    rintro _ ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change D.b i ⬝ᵥ T g x = 0
    rw [D.h_split (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) g]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      dotProduct_add,dotProduct_smul,kill,smul_zero,add_zero]
  have bad := (P.high _ xn).trans (Submodule.finrank_mono sub)
  rw [D.one] at bad
  contradiction

end Triplet

theorem Physical.no_diagonal [FiniteDimensional K H] [CharZero K] [IsAlgClosed K]
    (P : Physical T) (gen : Typical T f) (fn : f ≠ 0)
    (rank : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range)
    (v : Fin 3 → V K) (h : Fin 3 → H) (b : Fin 3 → V K)
    (α : H ≃ₗ[K] P3 K) (l : V K →ₗ[K] P3 K)
    (fv : ∀ i, f ⬝ᵥ v i = 0)
    (lv : ∀ i j, l (v i) j = if j = i then 1 else 0)
    (ah : ∀ i j, α (h i) j = if j = i then 1 else 0)
    (eq : ∀ i g x, f ⬝ᵥ x = 0 → b i ⬝ᵥ T g x = α g i * l x i) : False :=
  Triplet.excludes ⟨fn,v,h,b,α,l,fv,lv,ah,eq⟩ P gen rank

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Physical.no_diagonal

