module

public import AffineCharts40

@[expose] public section

/-! Transfer identities along an algebra character, by testing
vectors against their dual spaces. -/
namespace Length39.Charts
open Matrix Module
noncomputable section
variable {K X I : Type*} [Field K]
variable {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
variable {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]


def Pass (φ : R →ₐ[K] K) (f : X → K) (z : K) : Prop :=
  ∃ r : R, r.val = f ∧ φ r = z

namespace Pass
variable {f g : X → K} {z w : K}

theorem const (φ : R →ₐ[K] K) (c : K) : Pass φ (fun _ => c) c :=
  ⟨algebraMap K R c,rfl,φ.commutes c⟩

theorem add (hf : Pass φ f z) (hg : Pass φ g w) : Pass φ (fun x => f x + g x) (z+w) := by
  obtain ⟨r,rfl,rfl⟩ := hf
  obtain ⟨s,rfl,rfl⟩ := hg
  exact ⟨r+s,rfl,map_add _ _ _⟩

theorem mul (hf : Pass φ f z) (hg : Pass φ g w) : Pass φ (fun x => f x * g x) (z*w) := by
  obtain ⟨r,rfl,rfl⟩ := hf
  obtain ⟨s,rfl,rfl⟩ := hg
  exact ⟨r*s,rfl,map_mul _ _ _⟩

theorem sum [Fintype I] {u : I → X → K} {y : I → K}
    (hu : ∀ i, Pass φ (u i) (y i)) :
    Pass φ (fun x => ∑ i, u i x) (∑ i, y i) := by
  choose r hr he using hu
  refine ⟨∑ i, r i,?_,by rw [map_sum];simp only [he]⟩
  ext x
  simp [Finset.sum_apply,hr]

theorem unique (hf : Pass φ f z) (hg : Pass φ f w) : z = w := by
  obtain ⟨r,hr,rfl⟩ := hf
  obtain ⟨s,hs,rfl⟩ := hg
  exact congrArg φ (Subtype.ext (hr.trans hs.symm))

theorem eq_const (hf : Pass φ f z) (he : ∀ x, f x = w) : z = w :=
  hf.unique (by rw [funext he]; exact const φ w)

theorem mem (hf : Pass φ f z) : f ∈ R := by
  obtain ⟨r,rfl,_⟩ := hf
  exact r.property

theorem det [Fintype I] [DecidableEq I] {M : X → Matrix I I K} {N : Matrix I I K}
    (h : ∀ i j, Pass φ (fun x => M x i j) (N i j)) :
    Pass φ (fun x => (M x).det) N.det := by
  choose m hm he using h
  let U : Matrix I I R := Matrix.of m
  refine ⟨U.det,?_,?_⟩
  · funext x
    let t := (Pi.evalAlgHom K (fun _ : X => K) x).comp R.val
    change t.toRingHom U.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact congrFun (hm i j) x
  change φ.toRingHom U.det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact he i j

end Pass

def Spec (φ : R →ₐ[K] K) (f : X → A) (z : A) : Prop :=
  ∀ ℓ : Dual K A, Pass φ (fun x => ℓ (f x)) (ℓ z)

namespace Spec
variable {f : X → A} {z : A} {g : X → B} {w : B}

theorem const (φ : R →ₐ[K] K) (z : A) : Spec φ (fun _ => z) z :=
  fun ℓ => Pass.const φ (ℓ z)

theorem map (hf : Spec φ f z) (L : A →ₗ[K] B) : Spec φ (fun x => L (f x)) (L z) :=
  fun ℓ => hf (ℓ.comp L)

theorem add {u : X → A} {y : A} (hf : Spec φ f z) (hu : Spec φ u y) :
    Spec φ (fun x => f x + u x) (z+y) := by
  intro ℓ
  simp only [map_add]
  exact (hf ℓ).add (hu ℓ)

theorem smul {u : X → K} {y : K} (hf : Spec φ f z) (hu : Pass φ u y) :
    Spec φ (fun x => u x • f x) (y • z) := by
  intro ℓ
  simp only [map_smul,smul_eq_mul]
  exact hu.mul (hf ℓ)

theorem pair (hf : Spec φ f z) (hg : Spec φ g w) :
    Spec φ (fun x => (f x,g x)) (z,w) :=
  by
    have p := (hf.map (LinearMap.inl K A B)).add (hg.map (LinearMap.inr K A B))
    simpa using p

theorem sum [Fintype I] {u : I → X → A} {y : I → A}
    (hu : ∀ i, Spec φ (u i) (y i)) :
    Spec φ (fun x => ∑ i, u i x) (∑ i, y i) := by
  intro ℓ
  simp only [map_sum]
  exact Pass.sum (u:=fun i x => ℓ (u i x)) (fun i => hu i ℓ)

theorem app [FiniteDimensional K A] {p : X → A →ₗ[K] B} {q : A →ₗ[K] B}
    (hp : ∀ v : A, Spec φ (fun x => p x v) (q v)) (hf : Spec φ f z) :
    Spec φ (fun x => p x (f x)) (q z) := by
  let b := Module.finBasis K A
  have expand (L : A →ₗ[K] B) (v : A) : ∑ i, b.coord i v • L (b i) = L v := by
    have e := congrArg L (b.sum_repr v)
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e
  have p := sum (u:=fun i x => b.coord i (f x) • p x (b i))
    (y:=fun i => b.coord i z • q (b i)) (fun i => (hp (b i)).smul (hf (b.coord i)))
  simpa only [expand] using p

theorem bilin [FiniteDimensional K A] (hf : Spec φ f z) (hg : Spec φ g w)
    (L : A →ₗ[K] B →ₗ[K] C) : Spec φ (fun x => L (f x) (g x)) (L z w) :=
  app (p:=fun x => L.flip (g x)) (q:=L.flip w) (fun a => hg.map (L a)) hf

theorem zero (hf : Spec φ f z) (he : ∀ x, f x = 0) : z = 0 := by
  by_contra bad
  obtain ⟨ℓ,ne,_⟩ := Submodule.exists_le_ker_of_notMem
    (show z ∉ (⊥ : Submodule K A) from bad)
  exact ne ((hf ℓ).eq_const (fun x => by rw [he,map_zero]))

theorem exists_of_mem [FiniteDimensional K A] (φ : R →ₐ[K] K)
    (f : X → A) (reg : ∀ ℓ : Dual K A, (fun x => ℓ (f x)) ∈ R) :
    ∃ z : A, Spec φ f z := by
  let U := (LinearMap.pi fun x => (LinearMap.applyₗ (M₂:=K) (f x))).codRestrict
    R.toSubmodule reg
  obtain ⟨z,hz⟩ := (Module.evalEquiv K A).surjective (φ.toLinearMap.comp U)
  exact ⟨z,fun ℓ => ⟨U ℓ,rfl,(DFunLike.congr_fun hz ℓ).symm⟩⟩

end Spec
end
end Length39.Charts
