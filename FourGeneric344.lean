module

public import FourNoThree344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! Small genericity lemmas for the middle coefficient matrices. -/

def Gen (p : V K → Prop) := ∃ q : MvPolynomial (Fin 4) K, q ≠ 0 ∧
  ∀ y, MvPolynomial.eval y q ≠ 0 → p y

namespace Gen
variable {p q : V K → Prop}

theorem pure (h : ∀ y, p y) : Gen p :=
  ⟨1,one_ne_zero,fun y _ => h y⟩

theorem mono (h : Gen p) (le : ∀ y, p y → q y) : Gen q := by
  obtain ⟨f,hf,ok⟩ := h
  exact ⟨f,hf,fun y hy => le y (ok _ hy)⟩

theorem both (hp : Gen p) (hq : Gen q) : Gen (fun y => p y ∧ q y) := by
  obtain ⟨f,hf,ok⟩ := hp
  obtain ⟨g,hg,ok'⟩ := hq
  refine ⟨f*g,mul_ne_zero hf hg,?_⟩
  intro y hy
  rw [map_mul,mul_ne_zero_iff] at hy
  exact ⟨ok _ hy.1,ok' _ hy.2⟩

theorem all {p : I → V K → Prop} (h : ∀ i, Gen (p i)) : Gen (fun y => ∀ i, p i y) := by
  unfold Gen at h
  choose f hn good using h
  obtain ⟨g,hg,ok⟩ := polynomial_open_finset f hn
  exact ⟨g,hg,fun y hy i => good i y (ok y hy i)⟩

theorem avoid (L : Submodule K (V K)) : Gen (fun y => y ∈ L → L = ⊤) := by
  obtain ⟨g,hg,ok⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : M4 K)) (fun _ : Unit => L)
  refine ⟨g,hg,?_⟩
  intro y hy mem
  apply top_unique
  intro x _
  have v := ok y hy () () (by rw [one_mulVec];exact mem) x
  rwa [one_mulVec] at v

theorem nonzero (x : V K) : Gen (fun y => x ⬝ᵥ y = 0 → x = 0) := by
  apply (avoid (dotProductBilin K K x).ker).mono
  intro y h hy
  have e : (dotProductBilin K K x).ker = ⊤ := h hy
  have z : dotProductBilin K K x = 0 := LinearMap.ker_eq_top.mp e
  exact (dotProductEquiv K (Fin 4)).injective (z.trans (map_zero _).symm)

def polynomial (x : V K) :=
  matrixVectorPolynomial (vecMulVec (Pi.single (0 : Fin 4) 1) x) 0

theorem eval (x y : V K) : MvPolynomial.eval y (polynomial x) = x ⬝ᵥ y := by
  simp [polynomial,matrixVectorPolynomial_eval,vecMulVec_mulVec]

theorem quad (x y u v : V K) :
    Gen (fun z => (x ⬝ᵥ z)*(y ⬝ᵥ z) = (u ⬝ᵥ z)*(v ⬝ᵥ z) →
      ∀ w, (x ⬝ᵥ w)*(y ⬝ᵥ w) = (u ⬝ᵥ w)*(v ⬝ᵥ w)) := by
  let f := polynomial x * polynomial y - polynomial u * polynomial v
  by_cases zero : f = 0
  · apply pure
    intro _ _ w
    have h := congrArg (MvPolynomial.eval w) zero
    simpa only [f,map_sub,map_mul,eval,map_zero,sub_eq_zero] using h
  refine ⟨f,zero,?_⟩
  intro z hz h
  exact (hz (by rw [show f = polynomial x * polynomial y - polynomial u * polynomial v from rfl,
    map_sub,map_mul,map_mul,eval,eval,eval,eval,h,sub_self])).elim

theorem line (x z : V K) (orth : ∀ w, x ⬝ᵥ w = 0 → z ⬝ᵥ w = 0) :
    z ∈ Submodule.span K {x} := by
  rw [← coordinateOrthogonal_involutive (Submodule.span K {x})]
  intro w hw
  exact (dotProduct_comm _ _).trans (orth w (hw _ (Submodule.mem_span_singleton_self _)))

theorem scalar (L : Submodule K (V K)) (d : 2 ≤ finrank K L)
    (T : End K (V K))
    (h : ∀ x ∈ L, ∀ y ∈ L, ∀ z, (T x ⬝ᵥ z)*(y ⬝ᵥ z) = (T y ⬝ᵥ z)*(x ⬝ᵥ z)) :
    ∃ c : K, ∀ x ∈ L, T x = c • x := by
  obtain ⟨x,hx,xn⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have not : ¬L ≤ Submodule.span K {x} := by
    intro le
    have e := Submodule.finrank_mono le
    rw [finrank_span_singleton xn] at e
    omega
  obtain ⟨y,hy,yn⟩ := Set.not_subset.mp not
  have ex : ∃ w, x ⬝ᵥ w = 0 ∧ y ⬝ᵥ w ≠ 0 := by
    by_contra! z
    exact yn (line x y z)
  obtain ⟨w,hw,wy⟩ := ex
  have kill (z : V K) (hz : x ⬝ᵥ z = 0) (live : y ⬝ᵥ z ≠ 0) : T x ⬝ᵥ z = 0 := by
    have e := h x hx y hy z
    rw [hz,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right live
  have mem : T x ∈ Submodule.span K {x} := by
    apply line
    intro z hz
    by_cases l : y ⬝ᵥ z = 0
    · have e := kill (z+w) (by rw [dotProduct_add,hz,hw,add_zero])
        (by rw [dotProduct_add,l,zero_add];exact wy)
      rwa [dotProduct_add,kill _ hw wy,add_zero] at e
    exact kill z hz l
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  obtain ⟨a,ha⟩ := exists_dotProduct_eq_one x xn
  have an : x ⬝ᵥ a ≠ 0 := by rw [dotProduct_comm,ha];exact one_ne_zero
  refine ⟨c,?_⟩
  intro v hv
  have eq (z) (nz : x ⬝ᵥ z ≠ 0) : T v ⬝ᵥ z = (c • v) ⬝ᵥ z := by
    have r := h x hx v hv z
    rw [← hc,smul_dotProduct,smul_eq_mul] at r
    rw [smul_dotProduct,smul_eq_mul]
    apply mul_right_cancel₀ nz
    rw [← r]
    ring
  apply (dotProductEquiv K (Fin 4)).injective
  apply LinearMap.ext
  intro z
  change T v ⬝ᵥ z = (c • v) ⬝ᵥ z
  by_cases nz : x ⬝ᵥ z = 0
  · have e := eq (z+a) (by rw [dotProduct_add,nz,zero_add];exact an)
    rw [dotProduct_add,dotProduct_add,eq _ an] at e
    exact add_right_cancel e
  exact eq z nz

theorem eigen (L : Submodule K (V K)) (d : 2 ≤ finrank K L)
    (T : End K (V K)) :
    Gen (fun η => (∀ v ∈ L, v ⬝ᵥ η = 0 → T v ⬝ᵥ η = 0) →
      ∃ c : K, ∀ x ∈ L, T x = c • x) := by
  by_cases e : ∃ c : K, ∀ x ∈ L, T x = c • x
  · exact pure (fun _ _ => e)
  have ne := mt (scalar L d T) e
  push Not at ne
  obtain ⟨x,hx,y,hy,z,neq⟩ := ne
  apply (quad (T x) y (T y) x).mono
  intro η ok v
  have eq := v ((y ⬝ᵥ η) • x - (x ⬝ᵥ η) • y)
    (L.sub_mem (L.smul_mem _ hx) (L.smul_mem _ hy)) (by
      rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,sub_eq_zero,mul_comm,mul_comm (x ⬝ᵥ η)] at eq
  exact (neq (ok eq z)).elim

end Gen

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Gen.eigen

