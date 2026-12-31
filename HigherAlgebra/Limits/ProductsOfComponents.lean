module

public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Monoidal.OperationPairing
import HigherAlgebra.FinitePointed.AdjoinLast
import HigherAlgebra.Monoidal.FinalUnit
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Objects that are products of their components

Let `π : E ⥤ Fin∗` be a functor of ordinary categories with coCartesian lifts such that objects and
maps decompose into components. Let `P` be a functor from `E` to the homotopy category of a
quasicategory `D` that inverts the coCartesian maps over active maps. We prove that `P` carries
every object to the product of the values of its components, if this is true for objects with no
component and for objects with two components.
-/

public section

open CategoryTheory Functor SSet
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory

universe u v₁ u₁

namespace HigherAlgebra.IsSymmetricMonoidalFibration

variable {E : Type u₁} [Category.{v₁} E] {π : E ⥤ FinitePointed.{u}}
  {D : SSet.{u}} [D.Quasicategory] {P : E ⥤ D.HomotopyCategory}

omit [Category.{v₁} E] in
/-- Suppose that `X` is the product of the `Y j`, and that each `Y j` is the product of those `Z i`
with `q i = j`. Then `X` is the product of the `Z i`. -/
private theorem exhibitsProduct_of_fibers {I J : Type u} (q : I → J) {X : D.HomotopyCategory}
    {Y : J → D.HomotopyCategory} {Z : I → D.HomotopyCategory} {φ : ∀ j, X ⟶ Y j}
    {θ : ∀ i, X ⟶ Z i} (hφ : ExhibitsProduct φ)
    (h : ∀ j, ∃ ψ : ∀ l : {i // q i = j}, Y j ⟶ Z l.1, ExhibitsProduct ψ ∧
      ∀ l, φ j ≫ ψ l = θ l.1) : ExhibitsProduct θ := by
  choose ψ hψ hθ using h
  refine (ExhibitsProduct.equiv_comp_iff (Equiv.sigmaFiberEquiv q)).1 ?_
  have h' : ExhibitsProduct fun s : Σ j, {i // q i = j} ↦ θ s.2.1 := by
    simpa only [hθ] using hφ.sigma hψ
  exact h'

/-- The map `⟨n + 1⟩ ⟶ ⟨2⟩` that sends the last element to the second element and the other
ordinary elements to the first element. -/
private def separateLast (n : ℕ) : FinitePointed.obj.{u} (n + 1) ⟶ .obj 2 :=
  ⟨Option.map fun i ↦ ⟨Fin.lastCases (motive := fun _ ↦ Fin 2) 1 (fun _ ↦ 0) i.down⟩, rfl⟩

private theorem separateLast_toFun_castSucc (n : ℕ) (i : Fin n) :
    (separateLast.{u} n).toFun (some ⟨i.castSucc⟩) = some ⟨(0 : Fin 2)⟩ :=
  congrArg (fun j : Fin 2 ↦ some (ULift.up j)) (Fin.lastCases_castSucc ..)

private theorem separateLast_toFun_last (n : ℕ) :
    (separateLast.{u} n).toFun (some ⟨Fin.last n⟩) = some ⟨(1 : Fin 2)⟩ :=
  congrArg (fun j : Fin 2 ↦ some (ULift.up j)) (Fin.lastCases_last ..)

private theorem separateLast_comp_ρ_zero (n : ℕ) :
    separateLast n ≫ ρ (.obj 2) ⟨(0 : Fin 2)⟩ =
      adjoinLastToId.app (.obj n) ≫ toOne (.obj.{u} n) := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · rfl
  · change (ρ _ _).toFun ((separateLast n).toFun _) = (toOne _).toFun (adjoinLastToIdFun _ _)
    induction x using Fin.lastCases with
    | last =>
      rw [separateLast_toFun_last, ρ_toFun]
      simpa [toOne] using adjoinLastToIdFun_last (.obj.{u} n)
    | cast i =>
      rw [separateLast_toFun_castSucc, ρ_toFun]
      simp [toOne]

private theorem separateLast_comp_ρ_one (n : ℕ) :
    separateLast n ≫ ρ (.obj 2) ⟨(1 : Fin 2)⟩ = ρ (.obj.{u} (n + 1)) ⟨Fin.last n⟩ := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · rfl
  · change (ρ _ _).toFun ((separateLast n).toFun _) = _
    induction x using Fin.lastCases with
    | last => rw [separateLast_toFun_last, ρ_toFun, ρ_toFun]; simp
    | cast i =>
      rw [separateLast_toFun_castSucc, ρ_toFun, ρ_toFun]
      simp

/-- Let `P` be a functor to the homotopy category of a quasicategory that inverts coCartesian maps
over active maps. If `P` carries objects with no component to final objects and objects with two
components to the product of the values of the components, then `P` carries each object to the
product of the values of its components. -/
theorem exhibitsProduct_map (H : IsSymmetricMonoidalFibration π)
    (hP : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N) {s t : E} (k : s ⟶ t),
      f.toFun ⁻¹' {none} = {none} →
      π.IsStronglyCocartesian f k → IsIso (P.map k))
    (h₀ : ∀ (z : ULift.{u} (Fin 0) → E) {s : E} (e : ∀ i, s ⟶ z i), π.obj s = .obj 0 →
      ExhibitsProduct fun i ↦ P.map (e i))
    (h₂ : ∀ (z : ULift.{u} (Fin 2) → E) {s : E} (e : ∀ i, s ⟶ z i),
      (∀ i, π.IsStronglyCocartesian (ρ (.obj 2) i) (e i)) → ExhibitsProduct fun i ↦ P.map (e i))
    {N : FinitePointed.{u}} {z : ULift.{u} (Fin N.arity) → E} {s : E} (e : ∀ i, s ⟶ z i)
    (hs : π.obj s = N) (he : ∀ i, π.IsStronglyCocartesian (ρ N i) (e i)) :
    ExhibitsProduct fun i ↦ P.map (e i) := by
  obtain ⟨n⟩ := N
  induction n generalizing s with
  | zero => exact h₀ z e hs
  | succ n ih =>
    let δ : FinitePointed.obj.{u} (n + 1) ⟶ .obj n := adjoinLastToId.app (.obj n)
    obtain ⟨t, a, ha⟩ := H.exists_isStronglyCocartesian hs (separateLast n)
    obtain ⟨y, d, hd⟩ := H.exists_components (IsHomLift.codomain_eq π (separateLast n) a)
    obtain ⟨r, b, hb⟩ := H.exists_isStronglyCocartesian hs δ
    have hsep : (separateLast.{u} n).toFun ⁻¹' {none} = {none} := by
      ext x
      cases x <;> simp [separateLast]
    have hPa : IsIso (P.map a) := hP _ a hsep ha
    have hlast : ExhibitsProduct fun i ↦ P.map (a ≫ d i) :=
      (h₂ y d hd).of_iso (asIso (P.map a)) (fun _ ↦ Iso.refl _) fun i ↦ by simp
    let q (i : ULift.{u} (Fin (n + 1))) : ULift.{u} (Fin 2) :=
      ⟨Fin.lastCases (motive := fun _ ↦ Fin 2) 1 (fun _ ↦ 0) i.down⟩
    have hq (i : Fin n) : q ⟨i.castSucc⟩ = ⟨0⟩ := congrArg ULift.up (Fin.lastCases_castSucc ..)
    have hq' : q ⟨Fin.last n⟩ = ⟨1⟩ := congrArg ULift.up (Fin.lastCases_last ..)
    refine exhibitsProduct_of_fibers q hlast ?_
    rintro ⟨j⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · -- The first component of `t` is the tensor product of the components of `r`.
      have h₁ : π.IsStronglyCocartesian (δ ≫ toOne (.obj n)) (a ≫ d ⟨0⟩) := by
        have h₀ : δ ≫ toOne (.obj n) = separateLast n ≫ ρ (.obj 2) ⟨(0 : Fin 2)⟩ :=
          (separateLast_comp_ρ_zero n).symm
        rw [h₀]
        exact Functor.IsStronglyCocartesian.comp (p := π) (f := separateLast n) (φ := a)
          (g := ρ (.obj 2) ⟨(0 : Fin 2)⟩) (ψ := d ⟨0⟩)
      let k : r ⟶ y ⟨0⟩ := IsStronglyCocartesian.map π δ b (g := toOne (.obj n)) rfl
        (a ≫ d ⟨0⟩)
      have hk : b ≫ k = a ≫ d ⟨0⟩ := IsStronglyCocartesian.fac ..
      have hk' : π.IsStronglyCocartesian (toOne (.obj n)) k := by
        rw [← hk] at h₁
        exact Functor.IsStronglyCocartesian.of_comp (p := π) (f := δ) (φ := b)
      have : IsIso (P.map k) := hP _ k (toOne_preimage_none _) hk'
      have hw (l : {i // q i = ⟨0⟩}) : ∃ w : r ⟶ z l.1, b ≫ w = e l.1 ∧
          ∀ m, l.1 = ⟨Fin.castSucc m⟩ → π.IsStronglyCocartesian (ρ (.obj n) ⟨m⟩) w := by
        obtain ⟨⟨i⟩, hi⟩ := l
        induction i using Fin.lastCases with
        | last => exact absurd (hq'.symm.trans hi) (by simp)
        | cast i =>
          have h₂ := he ⟨i.castSucc⟩
          have h₃ : δ ≫ ρ (.obj n) ⟨i⟩ = ρ (.obj (n + 1)) ⟨i.castSucc⟩ :=
            adjoinLastToId_app_comp_ρ (.obj n) i
          have h₄ : π.IsStronglyCocartesian (δ ≫ ρ (.obj n) ⟨i⟩)
            (e ⟨i.castSucc⟩) := h₃ ▸ h₂
          refine ⟨IsStronglyCocartesian.map π δ b (g := ρ (.obj n) ⟨i⟩) rfl (e ⟨i.castSucc⟩),
            IsStronglyCocartesian.fac .., fun m hm ↦ ?_⟩
          obtain rfl : i = m := Fin.castSucc_injective _ (ULift.up_injective hm)
          have h₅ : π.IsStronglyCocartesian (δ ≫ ρ (.obj n) ⟨i⟩) (b ≫
              IsStronglyCocartesian.map π δ b (g := ρ (.obj n) ⟨i⟩) rfl (e ⟨i.castSucc⟩)) := by
            rwa [IsStronglyCocartesian.fac]
          exact Functor.IsStronglyCocartesian.of_comp (p := π) (f := δ)
            (φ := b)
      choose w hw hw' using hw
      refine ⟨fun l ↦ inv (P.map k) ≫ P.map (w l), ?_, fun l ↦ ?_⟩
      · let ε : ULift.{u} (Fin n) ≃ {i // q i = ⟨0⟩} := Equiv.ofBijective
          (fun i ↦ ⟨⟨i.down.castSucc⟩, hq i.down⟩) ⟨fun i j h ↦ ULift.ext
            (Fin.castSucc_injective _ (congrArg (fun l ↦ l.1.down) h)), fun ⟨⟨i⟩, hi⟩ ↦ by
              induction i using Fin.lastCases with
              | last => exact absurd (hq'.symm.trans hi) (by simp)
              | cast i => exact ⟨⟨i⟩, rfl⟩⟩
        have h₆ := ih (z := fun i ↦ z ⟨i.down.castSucc⟩) (fun i ↦ w (ε i))
          (IsHomLift.codomain_eq π δ b) fun i ↦ hw' (ε i) _ rfl
        exact ((ExhibitsProduct.equiv_comp_iff ε).1 h₆).of_iso (asIso (P.map k)).symm
          (fun _ ↦ Iso.refl _) fun i ↦
            congrArg (inv (P.map k) ≫ ·) (Category.comp_id (P.map (w i))).symm
      · change P.map (a ≫ d ⟨0⟩) ≫ _ = _
        rw [← hk, P.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← P.map_comp, hw]
    · -- The second component of `t` is the last component of `s`.
      have h₁ : π.IsStronglyCocartesian (ρ (.obj (n + 1)) ⟨Fin.last n⟩) (a ≫ d ⟨1⟩) := by
        rw [← separateLast_comp_ρ_one]
        exact Functor.IsStronglyCocartesian.comp (p := π) (f := separateLast n) (φ := a)
          (g := ρ (.obj 2) ⟨(1 : Fin 2)⟩) (ψ := d ⟨1⟩)
      have hw (l : {i // q i = ⟨1⟩}) :
          ∃ w : y ⟨1⟩ ⟶ z l.1, (a ≫ d ⟨1⟩) ≫ w = e l.1 ∧ IsIso w := by
        obtain ⟨⟨i⟩, hi⟩ := l
        induction i using Fin.lastCases with
        | cast i => exact absurd ((hq i).symm.trans hi) (by simp)
        | last =>
          have h₂ := he ⟨Fin.last n⟩
          let w : y ⟨1⟩ ⟶ z ⟨Fin.last n⟩ := IsStronglyCocartesian.map π
            (ρ (.obj (n + 1)) ⟨Fin.last n⟩) (a ≫ d ⟨1⟩) (Category.comp_id _).symm (e ⟨Fin.last n⟩)
          have hw : (a ≫ d ⟨1⟩) ≫ w = e ⟨Fin.last n⟩ := IsStronglyCocartesian.fac ..
          have h₃ : π.IsStronglyCocartesian (ρ (.obj (n + 1)) ⟨Fin.last n⟩ ≫ 𝟙 _)
              ((a ≫ d ⟨1⟩) ≫ w) := by
            rwa [hw, Category.comp_id]
          have h₄ : π.IsStronglyCocartesian (𝟙 (FinitePointed.obj.{u} 1)) w :=
            Functor.IsStronglyCocartesian.of_comp (p := π)
              (f := ρ (.obj (n + 1)) ⟨Fin.last n⟩) (φ := a ≫ d ⟨1⟩)
          exact ⟨w, hw, IsStronglyCocartesian.isIso_of_base_isIso π
            (𝟙 (FinitePointed.obj.{u} 1)) w⟩
      choose w hw hw' using hw
      let : Unique {i // q i = ⟨1⟩} := ⟨⟨⟨⟨Fin.last n⟩, hq'⟩⟩, fun ⟨⟨i⟩, hi⟩ ↦ by
        induction i using Fin.lastCases with
        | cast i => exact absurd ((hq i).symm.trans hi) (by simp)
        | last => rfl⟩
      refine ⟨fun l ↦ P.map (w l), ExhibitsProduct.unique_iff.2 inferInstance, fun l ↦ ?_⟩
      exact (P.map_comp _ _).symm.trans (congrArg P.map (hw l))

end HigherAlgebra.IsSymmetricMonoidalFibration
