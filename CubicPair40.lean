module

public import CubicPin40

@[expose] public section

/-! Two coprime cubics generate all forms of the required degrees.
The rank conditions are used directly, without choosing a gcd. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}


abbrev J (K : Type*) [Field K] (k : ℕ) := ↥(H K k)

def pairMul (s t : K[X]) (n : ℕ) : J K n × J K n →ₗ[K] K[X] :=
  ((times s).comp (H K n).subtype).coprod ((times t).comp (H K n).subtype)

theorem pair_mem {s t : K[X]} (hs : s ∈ H K 3) (ht : t ∈ H K 3) (n : ℕ) :
    (pairMul s t n).range ≤ H K (3+n) := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  exact Submodule.add_mem _ (Forms.mul hs u.property) (Forms.mul ht v.property)

theorem pair_large {n : ℕ} (h : 3 ≤ n) : (pairMul (1:K[X]) (X^3) n).range = H K (3+n) := by
  apply le_antisymm (pair_mem (hom.mpr (by simp)) (hom.mpr (by rw [natDegree_X_pow])) _)
  intro p hp
  let r := (⟨p,hp⟩ : J K (3+n))
  have eq := congrArg Subtype.val (mon_sum r)
  change p = _ at eq
  rw [eq,Submodule.coe_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Submodule.coe_smul_of_tower,mon_val i.isLt]
  apply Submodule.smul_mem
  by_cases hi : i.val ≤ n
  · refine ⟨(⟨X^i.val,hom.mpr (by rw [natDegree_X_pow];exact hi)⟩,0),?_⟩
    change 1 * X^i.val + X^3 * 0 = _
    simp
  have low : 3 ≤ i.val := by omega
  refine ⟨(0,⟨X^(i.val-3),hom.mpr (by rw [natDegree_X_pow];omega)⟩),?_⟩
  change 1 * 0 + X^3 * X^(i.val-3) = _
  rw [mul_zero,zero_add,← pow_add,Nat.add_sub_of_le low]

def Coprime (s t : K[X]) : Prop :=
  s ∈ H K 3 ∧ t ∈ H K 3 ∧ (pairMul s t 4).range = H K 7 ∧
    (pairMul s t 7).range = H K 10


theorem factor {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (F : X →ₗ[K] Y) (G : Dual K X) (sub : F.ker ≤ G.ker) :
    ∃ L : Dual K Y, ∀ x, L (F x) = G x := by
  obtain ⟨R,hR⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨L,hL⟩ := (G.comp R).exists_extend
  refine ⟨L,?_⟩
  intro x
  have e : F (R (F.rangeRestrict x)) = F x :=
    congrArg Subtype.val (DFunLike.congr_fun hR (F.rangeRestrict x))
  have he : R (F.rangeRestrict x) - x ∈ F.ker := by rw [LinearMap.mem_ker,map_sub,e,sub_self]
  have z := LinearMap.mem_ker.mp (sub he)
  rw [map_sub] at z
  exact (DFunLike.congr_fun hL (F.rangeRestrict x)).trans (sub_eq_zero.mp z)

def byFour (s : K[X]) (hs : s ∈ H K 3) : J K 4 →ₗ[K] J K 7 :=
  ((times s).domRestrict (H K 4)).codRestrict (H K 7)
    (fun x => Forms.mul (n:=3) (m:=4) hs x.property)

theorem Coprime.nz {s t : K[X]} (h : Coprime s t) : s ≠ 0 := by
  intro he
  have le : H K 7 ≤ (H K 4).map (times t) := by
    rw [← h.2.2.1]
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact ⟨_,v.property,by change t*v.val = s*u.val+t*v.val;rw [he,zero_mul,zero_add]⟩
  have low := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  rw [Forms.dim,Forms.dim] at low
  contradiction

theorem Coprime.ker {s t : K[X]} (h : Coprime s t) (x : J K 7 × J K 7)
    (hx : pairMul s t 7 x = 0) :
    ∃ u : J K 4, x = (byFour t h.2.1 u,-byFour s h.1 u) := by
  let T := (byFour t h.2.1).prod (-(byFour s h.1))
  have inc : T.range ≤ (pairMul s t 7).ker := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change s*(t*u.val) + t*(-(s*u.val)) = 0
    rw [mul_neg,mul_left_comm s t,add_neg_cancel]
  have inj : Function.Injective T := by
    intro x y e
    exact Subtype.ext (mul_left_cancel₀ h.nz
      (neg_injective (congrArg Subtype.val (congrArg Prod.snd e))))
  have d := (pairMul s t 7).finrank_range_add_finrank_ker
  rw [h.2.2.2,Module.finrank_prod,Forms.dim,Forms.dim] at d
  have eq := Submodule.eq_of_le_of_finrank_le inc (by
    rw [LinearMap.finrank_range_of_inj inj,Forms.dim]
    omega)
  obtain ⟨u,hu⟩ := eq.ge (show x ∈ (pairMul s t 7).ker from hx)
  exact ⟨u,hu.symm⟩


variable {P : Type*} [AddCommGroup P] [Module K P]

def Fits (p : P →ₗ[K] K[X]) (L : K[X] →ₗ[K] V K) (D : P →ₗ[K] V K) :=
  ∀ u v w, w ∈ H K 4 → D u ⬝ᵥ L (p v*w) = D v ⬝ᵥ L (p u*w)

theorem readout {p : P →ₗ[K] K[X]} {L : K[X] →ₗ[K] V K} {D : P →ₗ[K] V K}
    (sub : ∀ u, p u ∈ H K 3) {u v : P} (h : Coprime (p u) (p v)) (good : Fits p L D) :
    ∃ ℓ : Dual K K[X], ∀ x g, g ∈ H K 7 → ℓ (p x*g) = D x ⬝ᵥ L g := by
  let test (x : P) := (dotProductBilin K K (D x)).comp (L.domRestrict (H K 7))
  let T := (test u).coprod (test v)
  have both : (pairMul (p u) (p v) 7).ker ≤ T.ker := by
    intro x hx
    obtain ⟨w,rfl⟩ := h.ker x hx
    change D u ⬝ᵥ L (p v*w.val) + D v ⬝ᵥ L (-(p u*w.val)) = 0
    rw [map_neg,dotProduct_neg,good _ _ _ w.property,add_neg_cancel]
  obtain ⟨ℓ,hℓ⟩ := factor _ _ both
  have l (g : K[X]) (hg : g ∈ H K 7) : ℓ (p u*g) = D u ⬝ᵥ L g := by
    have e := hℓ (⟨g,hg⟩,0)
    change ℓ (p u*g+p v*0) = D u ⬝ᵥ L g + D v ⬝ᵥ L 0 at e
    simpa using e
  have r (g : K[X]) (hg : g ∈ H K 7) : ℓ (p v*g) = D v ⬝ᵥ L g := by
    have e := hℓ (0,⟨g,hg⟩)
    change ℓ (p u*0+p v*g) = D u ⬝ᵥ L 0 + D v ⬝ᵥ L g at e
    simpa using e
  refine ⟨ℓ,?_⟩
  intro x g hg
  obtain ⟨⟨a,b⟩,rfl⟩ := h.2.2.1.ge hg
  change ℓ (p x*(p u*a.val + p v*b.val)) = D x ⬝ᵥ L (p u*a.val+p v*b.val)
  rw [mul_add,map_add,map_add,dotProduct_add,mul_left_comm (p x) (p u),
    mul_left_comm (p x) (p v),l _ (Forms.mul (n:=3) (m:=4) (sub x) a.property),r _ (Forms.mul (n:=3) (m:=4) (sub x) b.property),
    good u x _ a.property,good v x _ b.property]


end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.readout
