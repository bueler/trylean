import Mathlib.Tactic.Ring

theorem add_zero_right (n : ℕ) : n + 0 = n := by simp

theorem comm_custom (a b : ℕ) : a + b = b + a := by ring

theorem add_zero_left (n : ℕ) : 0 + n = n := by rw [comm_custom, add_zero_right]

-- Using multiple previous theorems to prove a new fact
theorem combined_identity (n m : ℕ) : (n + 0) * ((0 + m) + 0) = n * m := by
  rw [add_zero_right, add_zero_left, add_zero_right]
