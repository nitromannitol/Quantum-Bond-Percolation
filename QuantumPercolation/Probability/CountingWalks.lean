import QuantumPercolation.Probability.ConditionalWords
import Mathlib.Data.Matrix.Mul

/-! The alternating walk expansion of powers of the odd Gram matrix. -/

namespace QuantumPercolation.FiniteLaw

open scoped BigOperators

variable {e o : Type*}

/-- Each round chooses an even intermediate vertex and the next odd
vertex. The last chosen pair is read first by the recursion. -/
noncomputable def alternatingWeight (B : Matrix e o ℝ) : ∀ n, o → o → Word (e × o) n → ℝ
  | 0, x, y, _ => by
    classical
    exact if x = y then 1 else 0
  | n + 1, x, y, w =>
    B w.2.1 x * B w.2.1 w.2.2 * alternatingWeight B n w.2.2 y w.1

/-- Expand each Gram step into its even intermediate vertex. -/
theorem pow_transpose_mul_apply_eq_sum [Fintype e] [Fintype o] [DecidableEq o]
    (B : Matrix e o ℝ) (n : ℕ) (x y : o) :
    ((B.transpose * B) ^ n) x y = ∑ w, alternatingWeight B n x y w := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : x = y <;> simp [alternatingWeight, h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ih]
    change (∑ j, (∑ i, B i x * B i j) * ∑ w : Word (e × o) n, alternatingWeight B n j y w) =
      ∑ w : Word (e × o) n × (e × o), B w.2.1 x * B w.2.1 w.2.2 *
        alternatingWeight B n w.2.2 y w.1
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm

/-- The incidence entries required to carry a walk term. -/
noncomputable def alternatingEdges [DecidableEq e] [DecidableEq o] :
    ∀ n, o → Word (e × o) n → Finset (e × o)
  | 0, _, _ => ∅
  | n + 1, x, w =>
    insert (w.2.1, x) (insert w.2 (alternatingEdges n w.2.2 w.1))

/-- The directed sequence of odd vertices, including both ends when
the endpoint condition holds. -/
def alternatingSites : ∀ n, o → Word (e × o) n → List o
  | 0, x, _ => [x]
  | n + 1, x, w => x :: alternatingSites n w.2.2 w.1

def alternatingEnd : ∀ n, o → Word (e × o) n → o
  | 0, x, _ => x
  | n + 1, _, w => alternatingEnd n w.2.2 w.1

theorem alternatingWeight_binary [DecidableEq e] [DecidableEq o] (B : Matrix e o ℝ)
    (hbinary : ∀ i j, B i j = 0 ∨ B i j = 1) (n : ℕ) (x y : o) (w : Word (e × o) n) :
    alternatingWeight B n x y w =
      if alternatingEnd n x w = y ∧ ∀ ij ∈ alternatingEdges n x w, B ij.1 ij.2 = 1
        then 1 else 0 := by
  classical
  induction n generalizing x with
  | zero =>
    simp [alternatingWeight, alternatingEnd, alternatingEdges]
  | succ n ih =>
    rcases w with ⟨w, i, j⟩
    rw [alternatingWeight, ih]
    rcases hbinary i x with h₀ | h₁ <;> rcases hbinary i j with h₂ | h₃ <;>
      simp_all [alternatingEdges, alternatingEnd]

/-- Every odd site in a nontrivial walk is the endpoint of at least
one required incidence entry. -/
theorem alternatingSites_has_edge [DecidableEq e] [DecidableEq o] (n : ℕ) (x : o)
    (w : Word (e × o) (n + 1)) (v : o) (hv : v ∈ alternatingSites (n + 1) x w) :
    ∃ i, (i, v) ∈ alternatingEdges (n + 1) x w := by
  induction n generalizing x with
  | zero =>
    rcases w with ⟨w, i, j⟩
    change v ∈ x :: [j] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨i, Finset.mem_insert_self _ _⟩
    · exact ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  | succ n ih =>
    rcases w with ⟨w, i, j⟩
    change v ∈ x :: alternatingSites (n + 1) j w at hv
    rw [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨i, Finset.mem_insert_self _ _⟩
    · obtain ⟨a, ha⟩ := ih j w hv
      exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)⟩

end QuantumPercolation.FiniteLaw
