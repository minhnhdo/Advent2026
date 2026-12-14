import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f :=
  by
    have ⟨g, hg⟩ := h₁
    intro h
    have ⟨a, ha⟩ := h (fun x => g (f x x))
    simp [funext_iff] at ha
    apply hg (f a a)
    apply ha

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f :=
  lawvere { val := not, property := by simp } f
