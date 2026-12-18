import Init

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ReciprocalRounding

/-- Integer nearest rounding of a/b, with an even result at a tie. Use b > 0. -/
def rn (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2 * r < b then q else if b < 2 * r then q + 1 else q + q % 2

theorem rn_neighbors (a b : Nat) :
    (rn a b = a / b ∧ 2 * (a % b) ≤ b) ∨
    (rn a b = a / b + 1 ∧ b ≤ 2 * (a % b)) := by
  by_cases hl : 2 * (a % b) < b
  · exact Or.inl ⟨by simp [rn, hl], by omega⟩
  by_cases hu : b < 2 * (a % b)
  · exact Or.inr ⟨by simp [rn, hl, hu], by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (a / b) with h | h
  · exact Or.inl ⟨by simp [rn, hl, hu, h], by omega⟩
  · exact Or.inr ⟨by simp [rn, hl, hu, h], by omega⟩

theorem rn_half_even (a b : Nat) (h : 2 * (a % b) = b) : rn a b % 2 = 0 := by
  have he : rn a b = a / b + (a / b) % 2 := by simp [rn, h]
  rw [he, Nat.add_mod, Nat.mod_mod]
  rcases Nat.mod_two_eq_zero_or_one (a / b) with hp | hp <;> simp [hp]

theorem rn_error (a b : Nat) (hb : 0 < b) :
    2 * b * rn a b ≤ 2 * a + b ∧ 2 * a ≤ 2 * b * rn a b + b := by
  have hf : 2 * b * (a / b) + 2 * (a % b) = 2 * a := calc
    _ = 2 * (b * (a / b) + a % b) := by simp only [Nat.mul_add, Nat.mul_assoc]
    _ = _ := by rw [Nat.div_add_mod]
  have hr := Nat.mod_lt a hb
  rcases rn_neighbors a b with ⟨h, hd⟩ | ⟨h, hu⟩
  · rw [h]; omega
  · rw [h, Nat.mul_add, Nat.mul_one]; omega

def recip (n y : Nat) : Nat := rn (2 * n * n) y

/-- Both returned integers use common units 1/(2*n). The factors of two
convert the upper grid with spacing 1/n. -/
def direct (n x y : Nat) : Nat :=
  if x < y then rn (2 * n * x) y else 2 * rn (n * x) y

def twoStep (n x y : Nat) : Nat :=
  let z := x * recip n y
  if z < 2 * n * n then rn (2 * z) (2 * n) else 2 * rn z (2 * n)

def failures (n y : Nat) : List Nat :=
  ((List.range n).map (fun i => n + i)).filter (fun x => decide (direct n x y ≠ twoStep n x y))

def failureCount (n : Nat) : Nat :=
  (List.range n).foldl (fun c i => c + (failures n (n + i)).length) 0

theorem smallGrid :
    (List.range 8).map (fun i => failures 8 (8+i)) =
      [[], [12,13], [9,13], [9,13], [10,14], [], [11,15], [12,13,14]] ∧
    failureCount 8 = 13 ∧ failureCount 16 = 71 ∧
    direct 16 25 25 ≠ twoStep 16 25 25 := by decide

/-- Reciprocal residuals, not a proof of safety at every X. -/
theorem fourDivisorsArithmetic :
    recip 4096 4096 = 8192 ∧ recip 4096 4411 = 7607 ∧
    recip 4096 4551 = 7373 ∧ recip 4096 4915 = 6827 ∧
    7607 * 4411 = 2 * 4096 * 4096 + 45 ∧
    7373 * 4551 = 2 * 4096 * 4096 + 91 ∧
    6827 * 4915 = 2 * 4096 * 4096 + 273 := by decide

/-- Endpoint arithmetic for two polynomial integrals (both scaled by six)
and the weighted ratio 13/48. -/
theorem binaryPolynomialArithmetic :
    (6 * 2^2 - 2 * 2^3) - (6 - 2) = 4 ∧
    (2 * 2^3 - 3 * 2^2) + 1 = 5 ∧
    2 * 4 + 5 = 13 ∧ 8 * 6 = 48 := by decide

private theorem cancelStrict {k a b : Nat} (h : k * a < k * b) : a < b := by
  by_cases hh : a < b
  · exact hh
  · have hh' : b ≤ a := by omega
    exact False.elim ((Nat.not_le_of_gt h) (Nat.mul_le_mul_left k hh'))

private theorem proxyBelow {k x y j : Nat} (hxy : x < y) (ht : x*y < 2*k)
    (hu : 2*y*j ≤ 2*k + y) : x*j < k := by
  have hh : x+1 ≤ y := by omega
  have h1 := Nat.mul_le_mul_right (2*k) hh
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := Nat.mul_le_mul_left x hu
  rw [Nat.mul_add] at h2
  have h3 : x*(2*k) + x*y < y*(2*k) := by omega
  have h4 : x*(2*y*j) < y*(2*k) := Nat.lt_of_le_of_lt h2 h3
  exact cancelStrict (k := 2*y) (by
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h4)

private theorem proxyAbove {k x y j : Nat} (hxy : y < x) (ht : x*y < 2*k)
    (hl : 2*k ≤ 2*y*j + y) : k < x*j := by
  have hh : y+1 ≤ x := by omega
  have h1 := Nat.mul_le_mul_right (2*k) hh
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := Nat.mul_le_mul_left x hl
  rw [Nat.mul_add] at h2
  have h3 : y*(2*k) < x*(2*y*j) := by omega
  exact cancelStrict (k := 2*y) (by
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h3)

private theorem productBound {n x y : Nat} (hx : x < 2*n) (hy : y < 2*n) :
    x*y < 2*(2*n*n) := calc
  _ < (2*n)*(2*n) := Nat.mul_lt_mul_of_lt_of_lt hx hy
  _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem lowerGrid {n x y : Nat} (hy0 : 0 < y) (hx : x < 2*n) (hy : y < 2*n)
    (hxy : x < y) : x * recip n y < 2*n*n :=
  proxyBelow hxy (productBound hx hy) (rn_error (2*n*n) y hy0).1

theorem upperGrid {n x y : Nat} (hy0 : 0 < y) (hx : x < 2*n) (hy : y < 2*n)
    (hxy : y < x) : 2*n*n < x * recip n y :=
  proxyAbove hxy (productBound hx hy) (rn_error (2*n*n) y hy0).2

theorem lowerGridCounters {n x y : Nat} (hy0 : 0 < y) (hx : x < 2*n) (hy : y < 2*n)
    (hxy : x < y) :
    (direct n x y, twoStep n x y) =
      (rn (2*n*x) y, rn (2*(x*recip n y)) (2*n)) := by
  simp [direct, twoStep, hxy, lowerGrid hy0 hx hy hxy]

theorem upperGridCounters {n x y : Nat} (hy0 : 0 < y) (hx : x < 2*n) (hy : y < 2*n)
    (hxy : y < x) :
    (direct n x y, twoStep n x y) =
      (2*rn (n*x) y, 2*rn (x*recip n y) (2*n)) := by
  have h1 : ¬ x < y := Nat.not_lt_of_ge (Nat.le_of_lt hxy)
  have h2 : ¬ x * recip n y < 2*n*n := Nat.not_lt_of_ge (Nat.le_of_lt (upperGrid hy0 hx hy hxy))
  simp [direct, twoStep, h1, h2]

#print axioms rn_neighbors
#print axioms rn_half_even
#print axioms rn_error
#print axioms smallGrid
#print axioms fourDivisorsArithmetic
#print axioms binaryPolynomialArithmetic
#print axioms lowerGrid
#print axioms upperGrid
#print axioms lowerGridCounters
#print axioms upperGridCounters

private theorem upFloor (a b : Nat) (hb : 0 < b) :
    (2*a+b)/(2*b) = a/b + (if 2*(a%b)<b then 0 else 1) := by
  have ha := Nat.div_add_mod a b
  have hu : 2*a+b = (2*(a%b)+b) + (2*b)*(a/b) := calc
    _ = 2*(b*(a/b)+a%b)+b := by rw [ha]
    _ = _ := by simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
  rw [hu, Nat.add_mul_div_left _ _ (show 0 < 2*b by omega)]
  have hr := Nat.mod_lt a hb
  by_cases h : 2*(a%b) < b
  · have hh : 2*(a%b)+b < 2*b := by omega
    simp [h, Nat.div_eq_of_lt hh]
  · have hlo : (1:Nat)*(2*b) ≤ 2*(a%b)+b := by simp only [Nat.one_mul]; omega
    have hhi : 2*(a%b)+b < (Nat.succ 1)*(2*b) := by
      change 2*(a%b)+b < 2*(2*b)
      omega
    rw [Nat.div_eq_of_lt_le hlo hhi]; simp [h, Nat.add_comm]

theorem floorWithCorrection (a b : Nat) (hb : 0<b) :
    rn a b = (2*a+b)/(2*b) - (if 2*(a%b)=b ∧ (a/b)%2=0 then 1 else 0) := by
  rw [upFloor a b hb]
  by_cases hl : 2*(a%b) < b
  · have hd : 2*(a%b) ≠ b := by omega
    simp [rn, hl, hd]
  by_cases hu : b < 2*(a%b)
  · have hd : 2*(a%b) ≠ b := by omega
    simp [rn, hl, hu, hd]
  have he : 2*(a%b) = b := by omega
  rcases Nat.mod_two_eq_zero_or_one (a/b) with hp | hp <;> simp [rn, he, hp]

#print axioms floorWithCorrection

end ReciprocalRounding
