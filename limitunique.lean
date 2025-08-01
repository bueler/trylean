import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Sequences

-- Definition of sequence convergence
def converges_to (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

-- Helper lemma: if |x| < ε for all ε > 0, then x = 0
lemma abs_lt_all_pos_imp_zero (x : ℝ) : (∀ ε > 0, |x| < ε) → x = 0 := by
  intro h
  by_cases xiszero : x = 0
  · exact xiszero
  · exfalso
    have absxispos : |x| > 0 := abs_pos.mpr xiszero
    have := h |x| absxispos
    exact lt_irrefl |x| this

-- Helper: triangle inequality step for limit difference
lemma triangle_for_limits (a : ℕ → ℝ) (L₁ L₂ : ℝ) (N : ℕ) :
  |L₁ - L₂| ≤ |a N - L₁| + |a N - L₂| := by
  calc |L₁ - L₂|
    = |L₁ - a N - (L₂ - a N)| := by simp
    _ ≤ |L₁ - a N| + |L₂ - a N| := abs_sub (L₁ - a N) (L₂ - a N)
    _ = |a N - L₁| + |a N - L₂| := by
      rw [abs_sub_comm (L₁) (a N)]
      rw [abs_sub_comm (L₂) (a N)]

-- Helper: if two sequences converge to L₁ and L₂, then |L₁ - L₂| can be made arbitrarily small
lemma limit_diff_small (a : ℕ → ℝ) (L₁ L₂ : ℝ) (h₁ : converges_to a L₁) (h₂ : converges_to a L₂) :
  ∀ ε > 0, |L₁ - L₂| < ε := by
  intro eps  -- variable
  intro hε   -- hypothesis
  -- Use ε/2 for each limit
  have half_eps_pos : eps / 2 > 0 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := h₁ (eps / 2) half_eps_pos
  obtain ⟨N₂, hN₂⟩ := h₂ (eps / 2) half_eps_pos
  let N := max N₁ N₂
  have bound₁ : |a N - L₁| < eps / 2 := hN₁ N (le_max_left N₁ N₂)
  have bound₂ : |a N - L₂| < eps / 2 := hN₂ N (le_max_right N₁ N₂)
  have triangle := triangle_for_limits a L₁ L₂ N
  calc |L₁ - L₂|
    ≤ |a N - L₁| + |a N - L₂| := triangle
    _ < eps / 2 + eps / 2 := add_lt_add bound₁ bound₂
    _ = eps := add_halves eps

-- Main theorem: uniqueness of limits
theorem limit_unique (a : ℕ → ℝ) (L₁ L₂ : ℝ)
  (h₁ : converges_to a L₁) (h₂ : converges_to a L₂) : L₁ = L₂ := by
  have diff_small := limit_diff_small a L₁ L₂ h₁ h₂
  have diff_zero := abs_lt_all_pos_imp_zero (L₁ - L₂) diff_small
  have : L₁ = L₁ - L₂ + L₂ := by simp
  rw [diff_zero] at this
  simp at this
  exact this
