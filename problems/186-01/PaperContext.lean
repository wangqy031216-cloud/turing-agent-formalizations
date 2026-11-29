import OAI.Combinatorics.SharpThreshold.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OpenAIMath186Extension
noncomputable section

abbrev Edge (n r : ℕ) := {e : Finset (Fin n) // e.card = r}
abbrev Config (n r : ℕ) := Edge n r → Bool

def permEdge {n r : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n r) : Edge n r :=
  ⟨e.1.map π.toEmbedding, by simpa using e.2⟩

def permuteConfig {n r : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n r) : Config n r :=
  fun e => x (permEdge π.symm e)

def VertexInvariant {n r : ℕ} (f : Config n r → Bool) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Config n r), f (permuteConfig π x) = f x

def weight {n r : ℕ} (p : ℝ) (x : Config n r) : ℝ := by
  classical
  exact Finset.univ.prod (fun e : Edge n r => if x e = true then p else 1 - p)

def mean {n r : ℕ} (p : ℝ) (f : Config n r → Bool) : ℝ := by
  classical
  exact Finset.univ.sum (fun x : Config n r => weight p x * OAI.Problem313.boolReal (f x))

def variance {n r : ℕ} (p : ℝ) (f : Config n r → Bool) : ℝ := by
  classical
  exact Finset.univ.sum (fun x : Config n r =>
    weight p x * (OAI.Problem313.boolReal (f x) - mean p f) ^ 2)

def edgeInfluence {n r : ℕ} (p : ℝ) (f : Config n r → Bool) (e : Edge n r) : ℝ := by
  classical
  exact Finset.univ.sum (fun x : Config n r =>
    if f (Function.update x e true) ≠ f (Function.update x e false) then weight p x else 0)

def totalInfluence {n r : ℕ} (p : ℝ) (f : Config n r → Bool) : ℝ := by
  classical
  exact Finset.univ.sum (fun e : Edge n r => edgeInfluence p f e)

end
end OpenAIMath186Extension
