module

public import HigherAlgebra.Operad.ChosenInputSections
import HigherAlgebra.SimplicialSet.JointlySurjectiveFamily

/-!
# Lifts to the family of coproduct diagrams

Let `family C` be the family of coproduct diagrams with values in a simplicial set `C`. A map
`f : K ⟶ family C` and a map `g` from `K` to the nerve of the category of pointed sets with a chosen
ordinary element, over the same map `K ⟶ N(Fin⁎)`, determine a map `component f g h : K ⟶ C`. Maps
to the family are equal if they have the same components on all simplices (`hom_ext`).

Let `b : B ⟶ N(Fin⁎)` be a map. We show that a lift of `b` to the family can be given by lifts on
some subobjects of `B` and by components on objects that cover the remaining sections
(`exists_lift`). If `j : A ⟶ B` is a monomorphism such that each section over a simplex outside of
`A` extends to exactly one section over `B`, then an extension of a lift on `A` to `B` is given by
an extension of each of its components (`exists_lift_of_sections`). For `B = Δ[n]` it is enough that
the simplices outside of `A` contain the last vertex and that the map from the first set to the set
at their first vertex is inert (`exists_lift_stdSimplex`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert)
open FinitePointed.ChosenInput

variable {A B C K L : SSet.{u}}

/-- The component of a map to the family at a compatible choice of ordinary elements. -/
noncomputable def component (f : K ⟶ (family C).left) (g : K ⟶ nerve ChosenInput.{u})
    (h : f ≫ (family C).hom = g ≫ nerveMap projection) : K ⟶ C :=
  pullback.lift f g h ≫ evaluation C

/-- Components are compatible with precomposition. -/
theorem comp_component (k : L ⟶ K) (f : K ⟶ (family C).left)
    (g : K ⟶ nerve ChosenInput.{u})
    (h : f ≫ (family C).hom = g ≫ nerveMap projection) :
    k ≫ component f g h = component (k ≫ f) (k ≫ g)
      (by rw [Category.assoc, h, Category.assoc]) := by
  rw [component, component, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- Equal maps have equal components. -/
theorem component_congr {f f' : K ⟶ (family C).left} {g g' : K ⟶ nerve ChosenInput.{u}}
    (hf : f = f') (hg : g = g') (h : f ≫ (family C).hom = g ≫ nerveMap projection) :
    component f g h = component f' g' (by rw [← hf, ← hg, h]) := by
  subst hf hg
  rfl

/-- The components of the map given by a diagram `F` are the values of `F`. -/
theorem component_classify_symm (b : K ⟶ FinitePointed.nerve.{u})
    (F : pullback b (nerveMap projection) ⟶ C) (k : L ⟶ K)
    (g : L ⟶ nerve ChosenInput.{u}) (h : k ≫ b = g ≫ nerveMap projection) :
    component (k ≫ ((classify b C).symm F).left) g
      ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (Over.w ((classify b C).symm F))).trans h)) =
        pullback.lift k g h ≫ F := by
  have e := classify_eq_restrict ((classify b C).symm F)
  rw [Equiv.apply_symm_apply] at e
  conv_rhs => rw [e, ← Category.assoc]
  rw [component]
  congr 1
  apply pullback.hom_ext <;> simp [restrict]

/-- Maps to the family with the same components on all simplices are equal. -/
theorem hom_ext {f f' : K ⟶ (family C).left} (h : f ≫ (family C).hom = f' ≫ (family C).hom)
    (H : ∀ (n : ℕ) (x : Δ[n] ⟶ K) (g : Δ[n] ⟶ nerve ChosenInput.{u})
      (hg : (x ≫ f) ≫ (family C).hom = g ≫ nerveMap projection),
      component (x ≫ f) g hg = component (x ≫ f') g
        (by rw [Category.assoc, ← h, ← Category.assoc, hg])) :
    f = f' := by
  let b := f ≫ (family C).hom
  let F : Over.mk b ⟶ family C := Over.homMk f rfl
  let F' : Over.mk b ⟶ family C := Over.homMk f' h.symm
  suffices F = F' from congrArg CommaMorphism.left this
  apply (classify b C).injective
  rw [classify_eq_restrict, classify_eq_restrict]
  ext ⟨⟨n⟩⟩ s
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective s
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
  have e := H n (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _)
    (by simpa using congrArg (x ≫ ·) pullback.condition)
  rw [component, component] at e
  refine congrArg SSet.yonedaEquiv ?_
  refine Eq.trans ?_ (e.trans (Eq.symm ?_)) <;> rw [← Category.assoc] <;> congr 1 <;>
    apply pullback.hom_ext <;> simp [restrict, F, F']

private theorem comp_lift_eq {U V W X Y Z : SSet.{u}} {r : X ⟶ Z} {s : Y ⟶ Z} {x : U ⟶ V}
    {y : U ⟶ W} {p : V ⟶ X} {q : V ⟶ Y} {hp : p ≫ r = q ≫ s} {p' : W ⟶ X} {q' : W ⟶ Y}
    {hp' : p' ≫ r = q' ≫ s} (h : x ≫ pullback.lift p q hp = y ≫ pullback.lift p' q' hp') :
    x ≫ p = y ≫ p' ∧ x ≫ q = y ≫ q' := by
  constructor
  · simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) h
  · simpa only [Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) h

/-- Let `B` be covered by maps `j a : A a ⟶ B` and, over the rest of `B`, let the compatible choices
of ordinary elements be covered by maps `t i : T i ⟶ B` with choices `g i`. Then a lift of
`b : B ⟶ N(Fin⁎)` to the family is given by compatible lifts on the `A a` and components on
the `T i`. -/
theorem exists_lift (b : B ⟶ FinitePointed.nerve.{u})
    {κ : Type*} {A : κ → SSet.{u}} (j : ∀ a, A a ⟶ B) (f : ∀ a, A a ⟶ (family C).left)
    (hf : ∀ a, f a ≫ (family C).hom = j a ≫ b) {ι : Type*} {T : ι → SSet.{u}}
    (t : ∀ i, T i ⟶ B) (g : ∀ i, T i ⟶ nerve ChosenInput.{u})
    (hg : ∀ i, t i ≫ b = g i ≫ nerveMap projection) (G : ∀ i, T i ⟶ C)
    (cover : ∀ (n : ℕ) (x : Δ[n] ⟶ B) (γ : Δ[n] ⟶ nerve ChosenInput.{u}),
      x ≫ b = γ ≫ nerveMap projection →
        (∃ a y, y ≫ j a = x) ∨ ∃ i y, y ≫ t i = x ∧ y ≫ g i = γ)
    (compat₀ : ∀ (n : ℕ) (a a' : κ) (x : Δ[n] ⟶ A a) (y : Δ[n] ⟶ A a'),
      x ≫ j a = y ≫ j a' → x ≫ f a = y ≫ f a')
    (compat₁ : ∀ (n : ℕ) (a : κ) (i : ι) (x : Δ[n] ⟶ A a) (y : Δ[n] ⟶ T i) (h : x ≫ j a = y ≫ t i),
      component (x ≫ f a) (y ≫ g i)
        (by rw [Category.assoc, hf, reassoc_of% h, hg, Category.assoc]) = y ≫ G i)
    (compat₂ : ∀ (n : ℕ) (i i' : ι) (y : Δ[n] ⟶ T i) (y' : Δ[n] ⟶ T i'), y ≫ t i = y' ≫ t i' →
      y ≫ g i = y' ≫ g i' → (∀ a (x : Δ[n] ⟶ A a), x ≫ j a ≠ y ≫ t i) → y ≫ G i = y' ≫ G i') :
    ∃ l : B ⟶ (family C).left, (∀ a, j a ≫ l = f a) ∧ ∃ hl : l ≫ (family C).hom = b,
      ∀ i, component (t i ≫ l) (g i) (by rw [Category.assoc, hl, hg]) = G i := by
  let π := nerveMap projection.{u}
  let P (a : κ) := pullback (j a ≫ b) π
  let c₀ (a) : P a ⟶ pullback b π := pullback.lift (pullback.fst _ _ ≫ j a) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])
  let Φ₀ (a) : P a ⟶ C := component (pullback.fst _ _ ≫ f a) (pullback.snd _ _)
    (by rw [Category.assoc, hf, pullback.condition])
  let c₁ (i) : T i ⟶ pullback b π := pullback.lift (t i) (g i) (hg i)
  let c : ∀ i : κ ⊕ ι, i.elim P T ⟶ pullback b π := Sum.rec c₀ c₁
  let Φ : ∀ i : κ ⊕ ι, i.elim P T ⟶ C := Sum.rec Φ₀ G
  have h₀₀ (n : ℕ) (a a' : κ) (x : Δ[n] ⟶ P a) (y : Δ[n] ⟶ P a') (h : x ≫ c₀ a = y ≫ c₀ a') :
      x ≫ Φ₀ a = y ≫ Φ₀ a' := by
    have h' := comp_lift_eq h
    refine (comp_component _ _ _ _).trans ((component_congr ?_ h'.2 _).trans
      (comp_component _ _ _ _).symm)
    simpa only [Category.assoc] using compat₀ n a a' (x ≫ pullback.fst _ _) (y ≫ pullback.fst _ _)
      (by simpa only [Category.assoc] using h'.1)
  have h₀₁ (n : ℕ) (a : κ) (i : ι) (x : Δ[n] ⟶ P a) (y : Δ[n] ⟶ T i) (h : x ≫ c₀ a = y ≫ c₁ i) :
      x ≫ Φ₀ a = y ≫ G i := by
    have h₁ : (x ≫ pullback.fst _ _) ≫ j a = y ≫ t i :=
      (Category.assoc _ _ _).trans (comp_lift_eq h).1
    have h₂ : x ≫ pullback.snd _ _ = y ≫ g i := (comp_lift_eq h).2
    rw [← compat₁ n a i _ y h₁]
    exact (comp_component _ _ _ _).trans (component_congr (Category.assoc _ _ _).symm h₂ _)
  have h₁₁ (n : ℕ) (i i' : ι) (y : Δ[n] ⟶ T i) (y' : Δ[n] ⟶ T i') (h : y ≫ c₁ i = y' ≫ c₁ i') :
      y ≫ G i = y' ≫ G i' := by
    have h' := comp_lift_eq h
    by_cases H : ∃ a, ∃ x : Δ[n] ⟶ A a, x ≫ j a = y ≫ t i
    · obtain ⟨a, x, hx⟩ := H
      rw [← compat₁ n a i x y hx, ← compat₁ n a i' x y' (hx.trans h'.1)]
      exact component_congr rfl h'.2 _
    · exact compat₂ n i i' y y' h'.1 h'.2 fun a x hx ↦ H ⟨a, x, hx⟩
  obtain ⟨H, hH⟩ : ∃ H : pullback b π ⟶ C, ∀ i, c i ≫ H = Φ i := by
    refine SimplicialSet.exists_desc_of_cover c Φ (fun n x ↦ ?_) (fun n i i' x y h ↦ ?_)
    · obtain ⟨a, y, hy⟩ | ⟨i, y, hy, hy'⟩ := cover n (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _)
        (by rw [Category.assoc, Category.assoc, pullback.condition])
      · refine ⟨.inl a, pullback.lift y (x ≫ pullback.snd _ _) (by
          rw [← Category.assoc, hy, Category.assoc, Category.assoc, pullback.condition]), ?_⟩
        apply pullback.hom_ext
        · simpa [c, c₀] using hy
        · simp [c, c₀]
      · refine ⟨.inr i, y, ?_⟩
        apply pullback.hom_ext
        · simpa [c, c₁] using hy
        · simpa [c, c₁] using hy'
    · rcases i with a | i <;> rcases i' with a' | i'
      · exact h₀₀ n a a' x y h
      · exact h₀₁ n a i' x y h
      · exact (h₀₁ n a' i y x h.symm).symm
      · exact h₁₁ n i i' x y h
  let L := (classify b C).symm H
  have hL : L.left ≫ (family C).hom = b := Over.w L
  refine ⟨L.left, fun a ↦ ?_, hL, fun i ↦ ?_⟩
  · refine hom_ext (by rw [Category.assoc, hL, hf]) fun n x γ hγ ↦ ?_
    have h₁ : (x ≫ j a) ≫ b = γ ≫ π := by simpa [hL] using hγ
    refine (component_congr (Category.assoc _ _ _).symm rfl _).trans
      ((component_classify_symm b H (x ≫ j a) γ h₁).trans ?_)
    have h₂ : pullback.lift (x ≫ j a) γ h₁ =
        pullback.lift x γ ((Category.assoc _ _ _).symm.trans h₁) ≫ c₀ a := by
      apply pullback.hom_ext <;> simp [c₀]
    refine (congrArg (· ≫ H) h₂).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hH (.inl a))).trans ?_))
    refine (comp_component _ _ _ _).trans (component_congr ?_ ?_ _) <;> simp
  · exact (component_classify_symm b H (t i) (g i) (hg i)).trans (hH (.inr i))

/-- Let `j : A ⟶ B` be a monomorphism such that each section over a simplex outside of `A` extends
to exactly one section over `B`. Then an extension of a lift on `A` to `B` is given by an extension
of each of its components. -/
theorem exists_lift_of_sections {A : SSet.{u}} (j : A ⟶ B) [Mono j]
    (b : B ⟶ FinitePointed.nerve.{u})
    (f : A ⟶ (family C).left) (hf : f ≫ (family C).hom = j ≫ b)
    (cover : ∀ (n : ℕ) (x : Δ[n] ⟶ B) (γ : Δ[n] ⟶ nerve ChosenInput.{u}),
      x ≫ b = γ ≫ nerveMap projection → (∃ y, y ≫ j = x) ∨
        ∃! g : B ⟶ nerve ChosenInput.{u}, b = g ≫ nerveMap projection ∧ x ≫ g = γ)
    (G : ∀ g : B ⟶ nerve ChosenInput.{u}, b = g ≫ nerveMap projection → (B ⟶ C))
    (hG : ∀ g hg, component f (j ≫ g) (by rw [hf, hg, Category.assoc]) = j ≫ G g hg) :
    ∃ l : B ⟶ (family C).left, j ≫ l = f ∧ ∃ hl : l ≫ (family C).hom = b,
      ∀ g hg, component l g (hl.trans hg) = G g hg := by
  obtain ⟨l, hl, hl', H⟩ := exists_lift b (κ := Unit) (fun _ ↦ j) (fun _ ↦ f) (fun _ ↦ hf)
    (T := fun _ ↦ B)
    (ι := {g : B ⟶ nerve ChosenInput.{u} // b = g ≫ nerveMap projection})
    (fun _ ↦ 𝟙 B) (fun g ↦ g.1) (fun g ↦ by rw [Category.id_comp]; exact g.2) (fun g ↦ G g.1 g.2)
    (fun n x γ h ↦ (cover n x γ h).imp (fun h ↦ ⟨(), h⟩) fun ⟨g, hg, _⟩ ↦
      ⟨⟨g, hg.1⟩, x, Category.comp_id x, hg.2⟩)
    (fun n _ _ x y h ↦ by rw [(cancel_mono j).1 h])
    (fun n _ g x y h ↦ by
      rw [Category.comp_id] at h
      subst h
      refine (component_congr rfl (Category.assoc _ _ _) _).trans
        ((comp_component x f (j ≫ g.1) (by
          rw [hf, Category.assoc, ← g.2])).symm.trans ?_)
      rw [hG g.1 g.2, Category.assoc])
    (fun n g g' x y h h' hx ↦ by
      simp only [Category.comp_id] at h hx
      subst h
      obtain ⟨y, hy⟩ | hu := cover n x (x ≫ g.1) (by rw [Category.assoc, ← g.2])
      · exact (hx () y hy).elim
      · obtain rfl : g = g' := Subtype.ext (hu.unique ⟨g.2, rfl⟩ ⟨g'.2, h'.symm⟩)
        rfl)
  exact ⟨l, hl (), hl', fun g hg ↦
    (component_congr (Category.id_comp l).symm rfl _).trans (H ⟨g, hg⟩)⟩

/-- Let `j : A ⟶ Δ[n]` be a monomorphism such that each simplex outside of `A` contains the last
vertex and the arrow from the vertex zero to its first vertex is inert. Then an extension of a lift
on `A` to `Δ[n]` is given by an extension of each of its components. -/
theorem exists_lift_stdSimplex {n : ℕ} (j : A ⟶ Δ[n]) [Mono j]
    (b : Δ[n] ⟶ FinitePointed.nerve.{u})
    (f : A ⟶ (family C).left) (hf : f ≫ (family C).hom = j ≫ b)
    (hj : ∀ (d : ℕ) (x : (Δ[n] : SSet.{u}) _⦋d⦌), x ∈ Set.range (j.app _) ∨
      x (Fin.last d) = Fin.last n ∧ IsInert (initialArrow b (x 0)))
    (G : ∀ g : Δ[n] ⟶ nerve ChosenInput.{u}, b = g ≫ nerveMap projection → (Δ[n] ⟶ C))
    (hG : ∀ g hg, component f (j ≫ g) (by rw [hf, hg, Category.assoc]) = j ≫ G g hg) :
    ∃ l : Δ[n] ⟶ (family C).left, j ≫ l = f ∧ ∃ hl : l ≫ (family C).hom = b,
      ∀ g hg, component l g (hl.trans hg) = G g hg := by
  refine exists_lift_of_sections j b f hf (fun d x γ h ↦ ?_) G hG
  obtain ⟨y, hy⟩ | ⟨h₁, h₂⟩ := hj d (yonedaEquiv x)
  · refine .inl ⟨yonedaEquiv.symm y, yonedaEquiv.injective ?_⟩
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hy]
  · exact .inr (existsUnique_section b x h₁ h₂ γ h)

end HigherAlgebra.Operad.CoproductDiagrams
