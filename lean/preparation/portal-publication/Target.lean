import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (energy : (Fin n → Bool) → ℝ)
    (targets : Finset (Fin n → Bool)),
    2 < targets.card →
    targets.card < 2 ^ n →
    ¬ (∀ t : Fin n → Bool,
      let amplitude : ℂ :=
        (Finset.univ.sum fun x : Fin n → Bool =>
          (-1 : ℂ) ^ (Finset.univ.sum fun j : Fin n =>
            if t j = true ∧ x j = true then (1 : ℕ) else 0) *
          Complex.exp (-Complex.I * (energy x : ℂ))) /
          (2 : ℂ) ^ n
      amplitude ≠ 0 ↔ t ∈ targets)
