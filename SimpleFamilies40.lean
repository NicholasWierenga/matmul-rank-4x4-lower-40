module

public import SymmetrySize40
public import OpenRank

@[expose] public section

/-! A large evaluation prevents both a common annihilator and two independent symmetrizers on one output line. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


abbrev eval (u : P3 K) : Rect K →ₗ[K] V K := LinearMap.applyₗ u

abbrev R (T : H →ₗ[K] P3 K →ₗ[K] V K) (u : P3 K) :=
  (symmSpace T).map (eval u)

abbrev Z (T : H →ₗ[K] P3 K →ₗ[K] V K) (u : P3 K) :=
  symmSpace T ⊓ (eval u).ker

def highPoint (T : H →ₗ[K] P3 K →ₗ[K] V K) := {x : P3 K | 3 ≤ finrank K (R T x)}

omit [FiniteDimensional K H] in
theorem point_open (live : (highPoint T).Nonempty) : OpenLine K (highPoint T) := by
  let G := symmSpace T
  let _ : AddCommGroup G := Submodule.addCommGroup (R:=K) _
  let E : P3 K →ₗ[K] G →ₗ[K] V K := G.subtype.flip
  obtain ⟨z,hz⟩ := live
  have bound : 3 ≤ finrank K G := le_trans (show 3 ≤ finrank K (R T z) from hz) (Submodule.finrank_map_le _ _)
  have eq : highPoint T = {x : P3 K | finrank K (E x).ker ≤ finrank K G - 3} := by
    ext x
    change 3 ≤ finrank K (G.map (eval x)) ↔ finrank K (E x).ker ≤ finrank K G - 3
    rw [← LinearMap.range_domRestrict]
    change 3 ≤ finrank K (E x).range ↔ _
    have := (E x).finrank_range_add_finrank_ker
    omega
  rw [eq]
  exact kernel_open E _

structure Rich (T : H →ₗ[K] P3 K →ₗ[K] V K) : Prop where
  cap : finrank K (symmSpace T) ≤ 4
  width : ∀ x, x ≠ 0 → 2 ≤ finrank K (R T x)
  simple : ∀ x ∈ highPoint T, ∃ F ∈ Z T x, F ≠ 0 ∧ finrank K F.range ≤ 1

namespace Rich
variable (A : Rich T)
include A

omit [FiniteDimensional K H] in
theorem low (x : P3 K) (xn : x ≠ 0) : finrank K (Z T x) ≤ 2 :=
  (show ∀ i j k : ℕ, 2 ≤ i → i+j=k → k ≤ 4 → j ≤ 2 by omega) _ _ _ (A.width _ xn)
    (count_kernel (eval x) (symmSpace T)) A.cap

omit [FiniteDimensional K H] in
theorem meets (hu : (highPoint T).Nonempty) {c : V K} (cn : c ≠ 0) :
    ∃ h x, c ⬝ᵥ T h x ≠ 0 := by
  by_contra! all
  obtain ⟨u,hu⟩ := hu
  let P : P3 K →ₗ[K] Rect K := 
    { toFun := fun p => (dotProductBilin K K p).smulRight c
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        change ((x+y) ⬝ᵥ u) • c = (x ⬝ᵥ u) • c + (y ⬝ᵥ u) • c
        rw [add_dotProduct,add_smul]
      map_smul' := by
        intro t x
        apply LinearMap.ext
        intro u
        change ((t • x) ⬝ᵥ u) • c = t • (x ⬝ᵥ u) • c
        rw [smul_dotProduct,smul_eq_mul,mul_smul] }
  have inj : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext i
    have eq : (x ⬝ᵥ Pi.single i 1) • c = 0 := DFunLike.congr_fun hx (Pi.single i 1)
    simpa using (smul_eq_zero.mp eq).resolve_right cn
  have sub : P.range ≤ symmSpace T := by
    rintro _ ⟨x,rfl⟩ h v w
    change ((x ⬝ᵥ v) • c) ⬝ᵥ T h w = ((x ⬝ᵥ w) • c) ⬝ᵥ T h v
    rw [smul_dotProduct,smul_dotProduct,all,all,smul_zero,smul_zero]
  have rank : finrank K P.range = 3 := by rw [LinearMap.finrank_range_of_inj inj];simp [P3]
  have line : P.range.map (eval u) ≤ Submodule.span K {c} := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨x ⬝ᵥ u,rfl⟩
  have d := (Submodule.finrank_mono line).trans_eq (finrank_span_singleton cn)
  have high : 3 ≤ finrank K ((symmSpace T).map (eval u)) := hu
  have mono := Submodule.finrank_mono (inf_le_inf_right (eval u).ker sub)
  have e := count_kernel (eval u) P.range
  have e' := count_kernel (eval u) (symmSpace T)
  have := A.cap
  omega

omit [FiniteDimensional K H] in
theorem one_image (hu : (highPoint T).Nonempty) {F G : Rect K}
    (hf : F ∈ symmSpace T) (hg : G ∈ symmSpace T)
    (fr : finrank K F.range ≤ 1) (gr : finrank K G.range ≤ 1)
    (x : P3 K) (nz : F x ≠ 0) (eq : F x = G x) : F = G := by
  obtain ⟨h,y,hit⟩ := A.meets hu nz
  have inside (C : Rect K) (d : finrank K C.range ≤ 1) (v : C x = F x) (w : P3 K) :
      C w ∈ Submodule.span K {F x} := by
    have sub : Submodule.span K {F x} ≤ C.range := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,v⟩
    exact (Submodule.eq_of_le_of_finrank_le sub (d.trans_eq (finrank_span_singleton nz).symm)).ge ⟨w,rfl⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (inside F fr rfl y)
  have ne : F x ⬝ᵥ T h x ≠ 0 := by
    intro z
    apply hit
    rw [hf h,← ha,smul_dotProduct,z,smul_zero]
  have fixed (w : P3 K) : F w ⬝ᵥ T h x = G w ⬝ᵥ T h x := by rw [hf h,eq,hg h x]
  apply LinearMap.ext
  intro w
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (inside F fr rfl w)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (inside G gr eq.symm w)
  have z := fixed w
  rw [← hs,← ht,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at z
  rw [← hs,← ht,mul_right_cancel₀ ne z]

end Rich

end
end Length39.Four.Chart
