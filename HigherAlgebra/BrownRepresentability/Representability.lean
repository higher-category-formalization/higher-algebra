module

public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Representable functors and weak gluing

Let `H` be a category with a family of objects `S a`, and let `F` be a contravariant functor from
`H` to sets. We give conditions under which `F` is representable
(`BrownRepresentability.exists_bijective`). The category `H` has coproducts and `F` turns them into
products. A span can be completed to a square on which `F` has a weak gluing property. For each
cocone `T` over a sequence of morphisms there is a cocone `Y` with a morphism to `T`, such that
every morphism from `S a` to `Y` factors through a stage of the sequence. The cocone `Y` may depend
on `T`. The objects `S a` detect isomorphisms.

The proof is the usual one. We attach copies of the objects `S a` to a given pair `(X, η)`, where
`η` is an element of `F X`, until the map from `Hom(S a, X)` to `F (S a)` is bijective for all `a`.
Two such pairs are isomorphic as soon as there is a morphism between them. This gives a pair which
represents `F`.
-/

public section

open CategoryTheory Limits Opposite

universe u v w

namespace HigherAlgebra.BrownRepresentability

variable {H : Type w} [Category.{v} H] (F : Hᵒᵖ ⥤ Type u)

/-- Every family of objects of `H` indexed by a type in `Type u` has a coproduct, and `F` turns this
coproduct into a product. -/
@[expose] def SendsCoproductsToProducts : Prop :=
  ∀ (I : Type u) (X : I → H), ∃ c : Cofan X, Nonempty (IsColimit c) ∧
    Function.Bijective fun (x : F.obj (op c.pt)) (i : I) ↦ F.map (c.inj i).op x

/-- Every pair of morphisms with the same source can be completed to a commutative square, such that
two elements of `F` on the middle objects with the same restriction come from the last object. -/
@[expose] def HasWeakGluing : Prop :=
  ∀ {A B C : H} (f : A ⟶ B) (g : A ⟶ C), ∃ (D : H) (h : B ⟶ D) (k : C ⟶ D), f ≫ h = g ≫ k ∧
    ∀ x y, F.map f.op x = F.map g.op y → ∃ z, F.map h.op z = x ∧ F.map k.op z = y

/-- Every cocone `T` over a sequence of morphisms `X 0 ⟶ X 1 ⟶ ⋯` receives a morphism from a cocone
`Y`, such that every morphism from an object `S a` to `Y` factors through some `X n`. -/
@[expose] def HasCompactTelescopes {A : Type*} (S : A → H) : Prop :=
  ∀ (X : ℕ → H) (e : ∀ n, X n ⟶ X (n + 1)) (T : H) (l : ∀ n, X n ⟶ T),
    (∀ n, e n ≫ l (n + 1) = l n) → ∃ (Y : H) (j : ∀ n, X n ⟶ Y) (r : Y ⟶ T),
      (∀ n, e n ≫ j (n + 1) = j n) ∧ (∀ n, j n ≫ r = l n) ∧
        ∀ (a : A) (g : S a ⟶ Y), ∃ (n : ℕ) (g' : S a ⟶ X n), g' ≫ j n = g

variable {F}

private theorem exists_binary (hF : SendsCoproductsToProducts F) (X Y : H) :
    ∃ (P : H) (inl : X ⟶ P) (inr : Y ⟶ P),
      (∀ {Z : H} (f : X ⟶ Z) (g : Y ⟶ Z), ∃ h : P ⟶ Z, inl ≫ h = f ∧ inr ≫ h = g) ∧
      (∀ x y, ∃ z, F.map inl.op z = x ∧ F.map inr.op z = y) ∧
      ∀ z z', F.map inl.op z = F.map inl.op z' → F.map inr.op z = F.map inr.op z' → z = z' := by
  obtain ⟨c, ⟨hc⟩, hb⟩ := hF (ULift.{u} Bool) fun i ↦ bif i.down then X else Y
  refine ⟨c.pt, c.inj ⟨true⟩, c.inj ⟨false⟩, fun {Z} f g ↦ ?_, fun x y ↦ ?_, fun z z' h h' ↦ ?_⟩
  · let d : ∀ i : ULift.{u} Bool, (bif i.down then X else Y) ⟶ Z
      | ⟨true⟩ => f
      | ⟨false⟩ => g
    exact ⟨Cofan.IsColimit.desc hc d, Cofan.IsColimit.fac hc d ⟨true⟩,
      Cofan.IsColimit.fac hc d ⟨false⟩⟩
  · let d : ∀ i : ULift.{u} Bool, F.obj (op (bif i.down then X else Y))
      | ⟨true⟩ => x
      | ⟨false⟩ => y
    obtain ⟨z, hz⟩ := hb.2 d
    exact ⟨z, congrFun hz ⟨true⟩, congrFun hz ⟨false⟩⟩
  · refine hb.1 (funext ?_)
    rintro ⟨_ | _⟩
    exacts [h', h]

/-- Parallel morphisms have a weak coequalizer on which elements of `F` can be glued. -/
private theorem exists_coequalizer (hF : SendsCoproductsToProducts F) (hF' : HasWeakGluing F)
    {A B : H} (f g : A ⟶ B) (b : F.obj (op B)) (hb : F.map f.op b = F.map g.op b) :
    ∃ (Q : H) (h : B ⟶ Q) (q : F.obj (op Q)), f ≫ h = g ≫ h ∧ F.map h.op q = b := by
  obtain ⟨P, inl, inr, hP, -, hP'⟩ := exists_binary hF A A
  obtain ⟨d, hd₁, hd₂⟩ := hP f g
  obtain ⟨m, hm₁, hm₂⟩ := hP (𝟙 A) (𝟙 A)
  obtain ⟨Q, h, k, hc, hQ⟩ := hF' d m
  obtain ⟨q, hq, -⟩ := hQ b (F.map f.op b) (hP' _ _
    (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hd₁, hm₁,
      op_id, Functor.map_id_apply])
    (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hd₂, hm₂,
      op_id, Functor.map_id_apply, hb]))
  refine ⟨Q, h, q, ?_, hq⟩
  rw [← hd₁, ← hd₂, Category.assoc, Category.assoc, hc, ← Category.assoc, ← Category.assoc, hm₁,
    hm₂]

variable {A : Type u} {S : A → H}

/-- Identify all pairs of morphisms `S a ⟶ X` with the same restriction of `η`. -/
private theorem exists_kill [LocallySmall.{u} H] (hF : SendsCoproductsToProducts F)
    (hF' : HasWeakGluing F) (S : A → H) (X : H) (η : F.obj (op X)) :
    ∃ (X' : H) (f : X ⟶ X') (η' : F.obj (op X')), F.map f.op η' = η ∧
      ∀ (a : A) (g h : S a ⟶ X), F.map g.op η = F.map h.op η → g ≫ f = h ≫ f := by
  let I : Type u := Σ a : A, {p : Shrink.{u} (S a ⟶ X) × Shrink.{u} (S a ⟶ X) //
    F.map ((equivShrink _).symm p.1).op η = F.map ((equivShrink _).symm p.2).op η}
  obtain ⟨c, ⟨hc⟩, hb⟩ := hF I fun i ↦ S i.1
  let d₁ : c.pt ⟶ X := Cofan.IsColimit.desc hc fun i ↦ (equivShrink _).symm i.2.1.1
  let d₂ : c.pt ⟶ X := Cofan.IsColimit.desc hc fun i ↦ (equivShrink _).symm i.2.1.2
  have h₁ (i : I) : c.inj i ≫ d₁ = (equivShrink _).symm i.2.1.1 := Cofan.IsColimit.fac hc _ i
  have h₂ (i : I) : c.inj i ≫ d₂ = (equivShrink _).symm i.2.1.2 := Cofan.IsColimit.fac hc _ i
  obtain ⟨X', f, η', hf, hη⟩ := exists_coequalizer hF hF' d₁ d₂ η (hb.1 (funext fun i ↦ by
    simp only [← Functor.map_comp_apply, ← op_comp, h₁, h₂]
    exact i.2.2))
  refine ⟨X', f, η', hη, fun a g h hgh ↦ ?_⟩
  let i : I := ⟨a, (equivShrink _ g, equivShrink _ h), by simpa using hgh⟩
  have e₁ : c.inj i ≫ d₁ = g := (h₁ i).trans (Equiv.symm_apply_apply _ _)
  have e₂ : c.inj i ≫ d₂ = h := (h₂ i).trans (Equiv.symm_apply_apply _ _)
  rw [← e₁, ← e₂, Category.assoc, Category.assoc, hf]

/-- Add copies of the objects `S a` to `X`, so that `η` restricts to all elements of `F (S a)`. -/
private theorem exists_attach (hF : SendsCoproductsToProducts F) (S : A → H) (X : H)
    (η : F.obj (op X)) :
    ∃ (X' : H) (f : X ⟶ X') (η' : F.obj (op X')), F.map f.op η' = η ∧
      ∀ (a : A) (x : F.obj (op (S a))), ∃ g : S a ⟶ X', F.map g.op η' = x := by
  obtain ⟨c, -, hb⟩ := hF (Σ a : A, F.obj (op (S a))) fun i ↦ S i.1
  obtain ⟨y, hy⟩ := hb.2 fun i ↦ i.2
  obtain ⟨P, inl, inr, -, hP, -⟩ := exists_binary hF X c.pt
  obtain ⟨z, hz₁, hz₂⟩ := hP η y
  refine ⟨P, inl, z, hz₁, fun a x ↦ ⟨c.inj ⟨a, x⟩ ≫ inr, ?_⟩⟩
  rw [op_comp, Functor.map_comp_apply, hz₂]
  exact congrFun hy ⟨a, x⟩

/-- Every pair `(X, η)` maps to a pair for which the maps `Hom(S a, X) → F (S a)` are bijective. -/
private theorem exists_extension [LocallySmall.{u} H] (hF : SendsCoproductsToProducts F)
    (hF' : HasWeakGluing F) (hS : HasCompactTelescopes S) (X : H) (η : F.obj (op X)) :
    ∃ (X' : H) (f : X ⟶ X') (η' : F.obj (op X')), F.map f.op η' = η ∧
      ∀ a : A, Function.Bijective fun g : S a ⟶ X' ↦ F.map g.op η' := by
  choose N κ θ hθ hκ using exists_kill hF hF' S
  obtain ⟨X₀, f₀, η₀, h₀, hsurj⟩ := exists_attach hF S X η
  -- The sequence of pairs.
  let E : ℕ → Σ X : H, F.obj (op X) :=
    fun n ↦ n.rec ⟨X₀, η₀⟩ fun _ p ↦ ⟨N p.1 p.2, θ p.1 p.2⟩
  let e (n : ℕ) : (E n).1 ⟶ (E (n + 1)).1 := κ (E n).1 (E n).2
  have he (n : ℕ) : F.map (e n).op (E (n + 1)).2 = (E n).2 := hθ _ _
  have he' (n : ℕ) (a : A) (g h : S a ⟶ (E n).1) :
      F.map g.op (E n).2 = F.map h.op (E n).2 → g ≫ e n = h ≫ e n := hκ _ _ a g h
  -- The cocone given by the mapping telescope.
  obtain ⟨c, ⟨hc⟩, hb⟩ := hF (ULift.{u} ℕ) fun n ↦ (E n.down).1
  obtain ⟨y, hy⟩ := hb.2 fun n ↦ (E n.down).2
  replace hy (n : ℕ) : F.map (c.inj ⟨n⟩).op y = (E n).2 := congrFun hy ⟨n⟩
  let s : c.pt ⟶ c.pt := Cofan.IsColimit.desc hc fun n ↦ e n.down ≫ c.inj ⟨n.down + 1⟩
  have hs (n : ℕ) : c.inj ⟨n⟩ ≫ s = e n ≫ c.inj ⟨n + 1⟩ := Cofan.IsColimit.fac hc _ ⟨n⟩
  obtain ⟨T, t, z, ht, hz⟩ := exists_coequalizer hF hF' s (𝟙 _) y (hb.1 (funext fun n ↦ by
    change F.map (c.inj ⟨n.down⟩).op _ = F.map (c.inj ⟨n.down⟩).op _
    rw [← Functor.map_comp_apply, ← op_comp, hs, op_comp, Functor.map_comp_apply, hy, he, op_id,
      Functor.map_id_apply, hy]))
  obtain ⟨Y, j, r, hj, hr, hfac⟩ := hS (fun n ↦ (E n).1) e T (fun n ↦ c.inj ⟨n⟩ ≫ t) fun n ↦ by
    rw [← Category.assoc, ← hs, Category.assoc, ht, Category.id_comp]
  have hη (n : ℕ) : F.map (j n).op (F.map r.op z) = (E n).2 := by
    rw [← Functor.map_comp_apply, ← op_comp, hr, op_comp, Functor.map_comp_apply, hz, hy]
  have hmono (a : A) (g : S a ⟶ Y) {n k : ℕ} (hnk : n ≤ k) (g' : S a ⟶ (E n).1)
      (hg : g' ≫ j n = g) : ∃ g'' : S a ⟶ (E k).1, g'' ≫ j k = g := by
    induction k, hnk using Nat.le_induction with
    | base => exact ⟨g', hg⟩
    | succ k _ ih =>
      obtain ⟨g'', h⟩ := ih
      exact ⟨g'' ≫ e k, by rw [Category.assoc, hj, h]⟩
  refine ⟨Y, f₀ ≫ j 0, F.map r.op z, ?_, fun a ↦ ⟨fun g h hgh ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [op_comp, Functor.map_comp_apply, hη]
    exact h₀
  · obtain ⟨n, g', hg⟩ := hfac a g
    obtain ⟨m, h', hh⟩ := hfac a h
    obtain ⟨g', hg⟩ := hmono a g (le_max_left n m) g' hg
    obtain ⟨h', hh⟩ := hmono a h (le_max_right n m) h' hh
    have key : g' ≫ e (max n m) = h' ≫ e (max n m) := by
      refine he' _ a _ _ ?_
      rw [← hη, ← Functor.map_comp_apply (f := (j _).op), ← Functor.map_comp_apply (f := (j _).op),
        ← op_comp, ← op_comp, hg, hh]
      exact hgh
    rw [← hg, ← hh, ← hj, ← Category.assoc, key, Category.assoc]
  · obtain ⟨g, hg⟩ := hsurj a x
    refine ⟨g ≫ j 0, ?_⟩
    change F.map (g ≫ j 0).op _ = x
    rw [op_comp, Functor.map_comp_apply, hη]
    exact hg

/-- **Brown representability.** Let `F` be a contravariant functor from `H` to sets which turns
coproducts into products and has the weak gluing property for spans. Suppose that a small family
of objects `S a` detects isomorphisms in `H`, and that `S a` has compact telescopes, so that
morphisms from `S a` to suitable cocones over sequences factor through a stage. Then `F` is
representable. -/
theorem exists_bijective [LocallySmall.{u} H] (hF : SendsCoproductsToProducts F)
    (hF' : HasWeakGluing F) (hS : HasCompactTelescopes S)
    (hS' : ∀ {X Y : H} (f : X ⟶ Y), (∀ a, Function.Bijective fun g : S a ⟶ X ↦ g ≫ f) → IsIso f) :
    ∃ (X : H) (η : F.obj (op X)), ∀ Y : H, Function.Bijective fun f : Y ⟶ X ↦ F.map f.op η := by
  have key {X Y : H} {η : F.obj (op X)} {θ : F.obj (op Y)} (f : X ⟶ Y) (hf : F.map f.op θ = η)
      (hη : ∀ a : A, Function.Bijective fun g : S a ⟶ X ↦ F.map g.op η)
      (hθ : ∀ a : A, Function.Bijective fun g : S a ⟶ Y ↦ F.map g.op θ) : IsIso f :=
    hS' f fun a ↦ ((hθ a).of_comp_iff' _).1 (by
      convert hη a using 2 with g
      simp [← hf])
  obtain ⟨c, -, hb⟩ := hF PEmpty.{u + 1} fun i ↦ i.elim
  obtain ⟨y, -⟩ := hb.2 fun i ↦ i.elim
  obtain ⟨X, -, η, -, hη⟩ := exists_extension hF hF' hS c.pt y
  refine ⟨X, η, fun Y ↦ ⟨fun f g hfg ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨Q, h, q, hq, hη'⟩ := exists_coequalizer hF hF' f g η hfg
    obtain ⟨X', k, θ, hθ, hb⟩ := exists_extension hF hF' hS Q q
    have : IsIso (h ≫ k) := key (h ≫ k) (by simp [hθ, hη']) hη hb
    rw [← cancel_mono (h ≫ k), ← Category.assoc, ← Category.assoc, hq]
  · obtain ⟨P, inl, inr, -, hP, -⟩ := exists_binary hF Y X
    obtain ⟨z, hz₁, hz₂⟩ := hP y η
    obtain ⟨X', k, θ, hθ, hb⟩ := exists_extension hF hF' hS P z
    have : IsIso (inr ≫ k) := key (inr ≫ k) (by simp [hθ, hz₂]) hη hb
    refine ⟨inl ≫ k ≫ inv (inr ≫ k), ?_⟩
    have h : F.map (inv (inr ≫ k)).op η = θ := by
      have h' : F.map (inr ≫ k).op θ = η := by simp [hθ, hz₂]
      rw [← h', ← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id,
        Functor.map_id_apply]
    change F.map (inl ≫ k ≫ inv (inr ≫ k)).op η = y
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h, hθ, hz₁]

end HigherAlgebra.BrownRepresentability
