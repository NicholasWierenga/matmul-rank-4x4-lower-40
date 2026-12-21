module

public import TraceTerms40

@[expose] public section

/-! Two noncommuting operators whose commutator has rank one, together with the identity, span a three-space. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {J : H →ₗ[K] End K (V K)} {e x y : H}

omit [FiniteDimensional K H] in
theorem independent (unit : J e = 1) (ne : bracket (J x) (J y) ≠ 0)
    (a b c : K) (zero : a • e + b • x + c • y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := congrArg J zero
  rw [map_add,map_add,map_smul,map_smul,map_smul,unit,map_zero] at h
  have cz : c = 0 := by
    have eq : c • bracket (J x) (J y) = 0 := by
      calc
        _ = bracket (J x) (a • 1 + b • J x + c • J y) := by
          unfold bracket
          rw [mul_add,mul_add,add_mul,add_mul,mul_smul_comm,mul_smul_comm,mul_smul_comm,
            smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,smul_sub]
          abel
        _ = 0 := by rw [h,bracket,mul_zero,zero_mul,sub_self]
    exact (smul_eq_zero.mp eq).resolve_right ne
  rw [cz,zero_smul,add_zero] at h
  have bz : b = 0 := by
    have eq : b • bracket (J x) (J y) = 0 := by
      calc
        _ = bracket (a • 1 + b • J x) (J y) := by
          unfold bracket
          rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
            mul_one,one_mul,smul_sub]
          abel
        _ = 0 := by rw [h,bracket,mul_zero,zero_mul,sub_self]
    exact (smul_eq_zero.mp eq).resolve_right ne
  rw [bz,zero_smul,add_zero] at h
  exact ⟨(smul_eq_zero.mp h).resolve_right one_ne_zero,bz,cz⟩

theorem decomp (unit : J e = 1) (ne : bracket (J x) (J y) ≠ 0)
    (dim : finrank K H = 3) (h : H) : ∃ a b c : K, a • e + b • x + c • y = h := by
  let T := (((LinearMap.id : K →ₗ[K] K).smulRight e).coprod
    ((LinearMap.id : K →ₗ[K] K).smulRight x)).coprod
    ((LinearMap.id : K →ₗ[K] K).smulRight y)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨a,b⟩,c⟩ z
    obtain ⟨za,zb,zc⟩ := independent unit ne a b c z
    exact Prod.ext (Prod.ext za zb) zc
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K ((K × K) × K) = finrank K H by
      rw [Module.finrank_prod,Module.finrank_prod,finrank_self,dim])).mp inj
  obtain ⟨⟨⟨a,b⟩,c⟩,z⟩ := onto h
  exact ⟨a,b,c,z⟩

end
end Length39.Four.Relations
