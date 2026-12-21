module

public import MMRank.JointSymmetrizerNZDimension

@[expose] public section

/-! Joint symmetrizers of the rectangular conductor family. -/
namespace Rank344
open MMRank Module

variable {K U S F Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

def blocked (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (u : U) : Submodule K S :=
  ⨅ z : Z, (B z u).ker

omit [FiniteDimensional K U] [FiniteDimensional K S] [FiniteDimensional K F]
  [FiniteDimensional K Z] in
theorem mem_blocked {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F} {u : U} {s : S} :
    s ∈ blocked B u ↔ ∀ z, B z u s = 0 :=
  Submodule.mem_iInf (fun z => (B z u).ker)

omit [FiniteDimensional K U] [FiniteDimensional K S] [FiniteDimensional K F]
  [FiniteDimensional K Z] in
theorem range_blocked {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F} {u : U}
    {C : U →ₗ[K] S} (hC : C ∈ jointSymmetrizer B) (hz : C u = 0) :
    C.range ≤ blocked B u := by
  rintro _ ⟨v, rfl⟩
  apply mem_blocked.mpr
  intro z
  rw [hC z u v, hz, map_zero]

omit [FiniteDimensional K U] [FiniteDimensional K Z] in
theorem capacity (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F)
    (hnz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
    (hs : finrank K S = 4) (hf : finrank K F = 3)
    (hz : 7 ≤ finrank K Z)
    (u : U) (hu : u ≠ 0) : finrank K (blocked B u) ≤ 1 := by
  have hi : Function.Injective (B.flip u) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    exact (hnz z u h).resolve_right hu
  have he := finrank_le_annihilator_capacity (blocked B u) ⊤ (B.flip u) hi
    (fun _ => le_top) (fun z _ h => mem_blocked.mp h z)
  rw [finrank_top, hf, hs] at he
  omega

omit [FiniteDimensional K F] [FiniteDimensional K Z] in
theorem singular_line {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F}
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    {C : U →ₗ[K] S} (hc : C ∈ jointSymmetrizer B) (hne : C ≠ 0)
    {u : U} (hu : u ≠ 0) (hcu : C u = 0) :
    C.range = blocked B u ∧ finrank K C.range = 1 := by
  have sub := range_blocked hc hcu
  have hp : finrank K C.range ≠ 0 := fun e =>
    hne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e))
  have hle := Submodule.finrank_mono sub
  have hb := cap u hu
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (by omega), by omega⟩

omit [FiniteDimensional K F] [FiniteDimensional K Z] in
theorem same_line {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F}
    (hu : finrank K U = 3)
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    {C D : U →ₗ[K] S} (hc : C ∈ jointSymmetrizer B) (hd : D ∈ jointSymmetrizer B)
    (rc : finrank K C.range = 1) (rd : finrank K D.range = 1) :
    C.range = D.range := by
  have het := Submodule.finrank_sup_add_finrank_inf_eq C.ker D.ker
  have hsup := (C.ker ⊔ D.ker).finrank_le
  have hkc := C.finrank_range_add_finrank_ker
  have hkd := D.finrank_range_add_finrank_ker
  have hn : C.ker ⊓ D.ker ≠ ⊥ := fun he => by
    rw [he, finrank_bot] at het
    omega
  obtain ⟨u, hmem, hne⟩ := (Submodule.ne_bot_iff _).mp hn
  have hce : C ≠ 0 := by intro e; rw [e, LinearMap.range_zero, finrank_bot] at rc; omega
  have hde : D ≠ 0 := by intro e; rw [e, LinearMap.range_zero, finrank_bot] at rd; omega
  exact (singular_line cap hc hce hne hmem.1).1.trans
    (singular_line cap hd hde hne hmem.2).1.symm

omit [FiniteDimensional K F] [FiniteDimensional K Z] in
theorem common_line {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F}
    (hu : finrank K U = 3) (hs : finrank K S = 4)
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    {H : Submodule K (U →ₗ[K] S)} (hsym : H ≤ jointSymmetrizer B)
    (hd : 5 ≤ finrank K H) :
    ∃ L : Submodule K S, finrank K L = 1 ∧ ∀ u : U, u ≠ 0 → L = blocked B u := by
  have get (u : U) (hn : u ≠ 0) :
      ∃ C ∈ H, C.range = blocked B u ∧ finrank K C.range = 1 := by
    let ev : H →ₗ[K] S := (LinearMap.applyₗ u).comp H.subtype
    have hker : ev.ker ≠ ⊥ := fun he => by
      have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
      omega
    obtain ⟨C,hc,hnc⟩ := (Submodule.ne_bot_iff _).mp hker
    exact ⟨C.val, C.property, singular_line cap (hsym C.property)
      (fun he => hnc (Subtype.ext he)) hn hc⟩
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K U)
  obtain ⟨u, hn⟩ := exists_ne (0 : U)
  obtain ⟨C,hc,_,rc⟩ := get u hn
  refine ⟨C.range, rc, ?_⟩
  intro v hv
  obtain ⟨D,hd',he,rd⟩ := get v hv
  exact (same_line hu cap (hsym hc) (hsym hd') rc rd).trans he

theorem range_in_line_dim {H : Submodule K (U →ₗ[K] S)}
    {L : Submodule K S} (h : ∀ C ∈ H, C.range ≤ L) :
    finrank K H ≤ finrank K U * finrank K L := by
  let g : H →ₗ[K] U →ₗ[K] L :=
    { toFun C := C.val.codRestrict L (fun u => h _ C.property ⟨u,rfl⟩)
      map_add' := by intro C D; ext; rfl
      map_smul' := by intro a C; ext; rfl }
  have hi : Function.Injective g := by
    intro C D he
    apply Subtype.ext
    ext u
    exact congrArg Subtype.val (DFunLike.congr_fun he u)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_linearMap] at hd

omit [FiniteDimensional K F] [FiniteDimensional K Z] in
theorem large_z_bound [IsAlgClosed K] {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F}
    (hu : finrank K U = 3) (hs : finrank K S = 4)
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    {H : Submodule K (U →ₗ[K] S)} (hsym : H ≤ jointSymmetrizer B) :
    finrank K H ≤ 4 := by
  by_contra! hn
  obtain ⟨L, hL, hblocked⟩ := common_line hu hs cap hsym hn
  let R : H →ₗ[K] U →ₗ[K] (S ⧸ L) :=
    { toFun C := L.mkQ.comp C.val
      map_add' := by intro C D; ext; simp
      map_smul' := by intro a C; ext; simp }
  have kh : finrank K R.ker ≤ 3 := by
    let G := R.ker.map H.subtype
    have hg : ∀ C ∈ G, C.range ≤ L := by
      rintro _ ⟨C, hC, rfl⟩ _ ⟨v,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero L).mp
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hC) v
    have hd := range_in_line_dim hg
    rw [hu, hL, mul_one] at hd
    simpa [G, Submodule.finrank_map_subtype_eq] using hd
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K U)
  let ev : U →ₗ[K] R.range →ₗ[K] (S ⧸ L) :=
    { toFun u := (LinearMap.applyₗ u).comp R.range.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have eqdim : finrank K U = finrank K (S ⧸ L) := by
    rw [Submodule.finrank_quotient, hu, hs, hL]
  have nz : ∀ u C, ev u C = 0 → u = 0 ∨ C = 0 := by
    rintro u ⟨_, C, rfl⟩ he
    by_cases h0 : u = 0
    · exact Or.inl h0
    have hm : C.val u ∈ L := (Submodule.Quotient.mk_eq_zero L).mp he
    right
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have hv : C.val v ∈ blocked B u := by
      apply mem_blocked.mpr
      intro z
      rw [hsym C.property z u v]
      by_cases hv0 : v = 0
      · simp [hv0]
      rw [hblocked v hv0] at hm
      exact mem_blocked.mp hm z
    rw [← hblocked u h0] at hv
    exact (Submodule.Quotient.mk_eq_zero L).mpr hv
  have hr := finrank_right_le_one_of_nonsingular_bilinear (K := K) (T := U)
    (U := ↥R.range) (V := S ⧸ L) eqdim ev nz
  have hsum := R.finrank_range_add_finrank_ker
  omega

theorem no_singular [IsAlgClosed K] (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F)
    (hnz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
    (hu : finrank K U = 3) (hs : finrank K S = 4) (hf : finrank K F = 3)
    (hz : 9 ≤ finrank K Z)
    {C : U →ₗ[K] S} (hc : C ∈ jointSymmetrizer B)
    {u : U} (hne : u ≠ 0) (hzero : C u = 0) : C = 0 := by
  by_contra he
  have rc := (singular_line (capacity B hnz hs hf (by omega)) hc he hne hzero).2
  have bound := jointSymmetrizer_capacity_of_kernel B hnz C hc u hne hzero
  rw [hs, hf, rc] at bound
  let g : Z →ₗ[K] C.ker →ₗ[K] (S ⧸ C.range) →ₗ[K] F :=
    { toFun z :=
      { toFun x := C.range.liftQ (B z x.val) (by
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.mem_ker, hc z x.val v, LinearMap.mem_ker.mp x.property, map_zero])
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have eqdim : finrank K Z = finrank K ((S ⧸ C.range) →ₗ[K] F) := by
    rw [Module.finrank_linearMap, Submodule.finrank_quotient, hs, hf, rc]
    omega
  have ng : ∀ z x, g z x = 0 → z = 0 ∨ x = 0 := by
    intro z x h
    have hz' : B z x.val = 0 := by
      ext v
      exact DFunLike.congr_fun h (C.range.mkQ v)
    exact (hnz z _ hz').imp_right (fun hh => Subtype.ext hh)
  let : Nontrivial Z := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K Z)
  have hk := finrank_right_le_one_of_nonsingular_bilinear eqdim g ng
  have hsum := C.finrank_range_add_finrank_ker
  omega

theorem high_rank_bound [IsAlgClosed K]
    (hu : finrank K U = 3) (hs : finrank K S = 4)
    {H : Submodule K (U →ₗ[K] S)}
    (hnz : ∀ C ∈ H, ∀ x : U, x ≠ 0 → C x = 0 → C = 0) :
    finrank K H ≤ 3 := by
  by_contra! hn
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K U)
  let : Nontrivial H := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K H)
  obtain ⟨u, hu0⟩ := exists_ne (0 : U)
  have hi : Function.Injective ((LinearMap.applyₗ u).comp H.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C hc
    exact Subtype.ext (hnz _ C.property u hu0 hc)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  have he : finrank K H = finrank K S := by omega
  have h := finrank_right_le_one_of_nonsingular_bilinear he H.subtype (by
    intro C x hz
    by_cases hx : x = 0
    · exact Or.inr hx
    exact Or.inl (Subtype.ext (hnz _ C.property x hx hz)))
  omega

end Rank344

