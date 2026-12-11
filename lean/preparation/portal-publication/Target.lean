import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∀ F : ℤ → Polynomial ℤ,
      F 1 = 1 →
      (∀ n : ℤ, 2 - (k : ℤ) ≤ n → n ≤ 0 → F n = 0) →
      (∀ n : ℤ,
        F n = F (n + (k : ℤ)) -
          (Finset.Ico 1 k).sum (fun j => Polynomial.X ^ j * F (n + (j : ℤ)))) →
      ∀ n : ℤ, n < 0 →
        let p := F n
        let amplitudes : Set ℝ :=
          (fun z : ℂ => ‖z‖ ^ k) ''
            {z : ℂ | p ≠ 0 ∧ z ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval z = 0}
        sSup (({0} : Set ℝ) ∪ amplitudes) ≤ ((n.natAbs / k : ℕ) : ℝ)
