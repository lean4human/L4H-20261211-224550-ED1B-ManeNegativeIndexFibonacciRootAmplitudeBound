-- trureturing-ref: 4b47bb3087a56cdf9424e0c8478b15720469ea2d
import Target
import D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound

/-!
Proof of the upper-bound clause of Mane's Conjecture 6.6
(arXiv:2507.11596v4, Section 6, printed page 20) for the frozen target `proposition`.

The trureturing module `D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound` at the pinned
commit proves `conjecture_6_6_upper_bound`: for `k ≥ 3` and `n < 0`, the amplitude of the
upstream polynomial `F k n = a k (1 - n).toNat` is at most `n.natAbs / k`. The upstream
amplitude is zero for the zero polynomial and otherwise the real supremum of `‖z‖ ^ k` over
the nonzero complex roots.

The bridge has two steps. First, every function satisfying the frozen initial values and
backward recurrence agrees with the upstream `a` at index `1 - m`, by strong induction on `m`
through the defining equation of `a`; the two recurrence sums agree after reversing the
summation range. Second, the frozen statistic is the supremum of the union of zero with the
same amplitude set, which is empty for the zero polynomial. For a nonzero polynomial the
root set is finite, so every amplitude lies below the upstream supremum, and zero lies below
the bound.

The upstream argument is the trureturing written and formal proof
Problems/mane-2026-negative-index-fibonacci-upper-bound.md at commit
4b47bb3087a56cdf9424e0c8478b15720469ea2d (Apache-2.0).
-/

open Polynomial

/-- A solution of the frozen initial values and backward recurrence agrees with the
upstream recursive coefficients `a k m` at index `1 - m`. -/
theorem ManeBridge.eq_a (k : ℕ) (hk : 3 ≤ k) (F : ℤ → Polynomial ℤ)
    (h1 : F 1 = 1)
    (h0 : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n ≤ 0 → F n = 0)
    (hrec : ∀ n : ℤ, F n = F (n + (k : ℤ)) -
      (Finset.Ico 1 k).sum (fun j => Polynomial.X ^ j * F (n + (j : ℤ)))) (m : ℕ) :
    F (1 - (m : ℤ)) = D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.a k m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.a]
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_left rfl]
      simpa using h1
    rw [ite_eq_right hm0]
    by_cases hmk : m < k
    · rw [ite_eq_left (Or.inr hmk)]
      exact h0 _ (by omega) (by omega)
    rw [ite_eq_right (by omega)]
    rw [hrec (1 - (m : ℤ))]
    have e1 : 1 - (m : ℤ) + (k : ℤ) = 1 - ((m - k : ℕ) : ℤ) := by omega
    rw [e1, ih (m - k) (by omega)]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range,
      Fin.sum_univ_eq_sum_range
        (fun i => (X : Polynomial ℤ) ^ (k - (i + 1)) *
          D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.a k (m - k + (i + 1))) (k - 1),
      ← Finset.sum_range_reflect
        (fun i => (X : Polynomial ℤ) ^ (k - (i + 1)) *
          D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.a k (m - k + (i + 1))) (k - 1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < k - 1 := Finset.mem_range.mp hi
    have e2 : 1 - (m : ℤ) + ((1 + i : ℕ) : ℤ) = 1 - ((m - 1 - i : ℕ) : ℤ) := by omega
    have e3 : k - (k - 1 - 1 - i + 1) = 1 + i := by omega
    have e4 : m - k + (k - 1 - 1 - i + 1) = m - 1 - i := by omega
    rw [e2, ih (m - 1 - i) (by omega), e3, e4]

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk F h1 h0 hrec n hn
  have hF : F n = D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n := by
    have hm := ManeBridge.eq_a k hk F h1 h0 hrec (1 - n).toNat
    have hidx : 1 - (((1 - n).toNat : ℕ) : ℤ) = n := by omega
    rw [hidx] at hm
    exact hm
  have hub := D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound hk hn
  intro p amplitudes
  refine csSup_le ⟨0, Set.mem_union_left _ (Set.mem_singleton _)⟩ ?_
  intro b hb
  rcases hb with hb | hb
  · rw [Set.mem_singleton_iff.mp hb]
    exact Nat.cast_nonneg _
  · obtain ⟨z, ⟨hp, hz, he⟩, rfl⟩ := hb
    have hp' : D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n ≠ 0 := hF ▸ hp
    have he' : ((D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n).map
        (Int.castRingHom ℂ)).eval z = 0 := hF ▸ he
    have hamp : D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound.amplitude k
        (D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n) =
        D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.zeta k
          (D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n) := by
      unfold D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound.amplitude
      exact ite_eq_right hp'
    rw [hamp] at hub
    refine le_trans ?_ hub
    unfold D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.zeta
    apply le_csSup
    · apply Set.Finite.bddAbove
      apply Set.Finite.image
      have hmap : (D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n).map
          (Int.castRingHom ℂ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hp'
      exact (Polynomial.finite_setOfPred_isRoot hmap).subset (fun w hw => hw.2)
    · exact ⟨z, ⟨hz, he'⟩, rfl⟩
