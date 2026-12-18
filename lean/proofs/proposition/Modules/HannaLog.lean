import HannaScaled
import Mathlib.RingTheory.PowerSeries.Derivative

namespace HannaLog

open PowerSeries

def auxiliary (A : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n ≤ 1 then 1 else 4 * (n : ℚ) / (4 * (n : ℚ)^2 - 1) * A n

def IsSequence (A : ℕ → ℚ) : Prop :=
  A 0 = 0 ∧ A 1 = 1 ∧
    mk A * mk (auxiliary A) = X * derivative (R := ℚ) (mk (auxiliary A))

def transform (h : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n ≤ 1 then n else (4 * (n : ℚ)^2 - 1) / (4 * (n : ℚ)) * h n

private theorem denom (n : ℕ) (hn : 2 ≤ n) : 4 * (n : ℚ)^2 - 1 ≠ 0 := by
  have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem recover (h : ℕ → ℚ) (h₀ : h 0 = 1) (h₁ : h 1 = 1) :
    auxiliary (transform h) = h := by
  funext n
  by_cases hn : n ≤ 1
  · rw [auxiliary, ite_eq_left hn]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact h₀.symm
    · exact h₁.symm
  have hd := denom n (by omega)
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [auxiliary, ite_eq_right hn, transform, ite_eq_right hn]
  field_simp

theorem recover_input (A : ℕ → ℚ) (h₀ : A 0 = 0) (h₁ : A 1 = 1) :
    transform (auxiliary A) = A := by
  funext n
  by_cases hn : n ≤ 1
  · rw [transform, ite_eq_left hn]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [h₀, h₁]
  have hd := denom n (by omega)
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [transform, ite_eq_right hn, auxiliary, ite_eq_right hn]
  field_simp

def rhs (h : ℕ → ℚ) (n : ℕ) : ℚ :=
  h (n-1) + ∑ k ∈ Finset.Icc 1 (n-2),
    (4 * ((k : ℚ) + 1)^2 - 1) / (4 * ((k : ℚ) + 1)) * h (k+1) * h (n-k-1)

private theorem convolution (h : ℕ → ℚ) (n : ℕ) (hn : 2 ≤ n) (h₀ : h 0 = 1) :
    coeff n (mk (transform h) * mk h) =
      (4 * (n : ℚ)^2 - 1) / (4 * (n : ℚ)) * h n + rhs h n := by
  have hs : Finset.range n.succ = insert n (insert 0 (insert 1 (Finset.Icc 2 (n-1)))) := by
    ext
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk (transform h)) * coeff j (mk h)), hs,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [coeff_mk, Nat.sub_self, h₀, mul_one, rhs]
  have ht : transform h n = (4 * (n : ℚ)^2 - 1) / (4 * (n : ℚ)) * h n :=
    ite_eq_right (by omega)
  have ht₀ : transform h 0 = 0 := by simp [transform]
  have ht₁ : transform h 1 = 1 := by simp [transform]
  rw [ht, ht₀, ht₁, zero_mul, zero_add, one_mul]
  congr 2
  refine Finset.sum_bij' (fun j _ => j-1) (fun k _ => k+1)
    (by intro j hj; simp only [Finset.mem_Icc] at *; omega)
    (by intro k hk; simp only [Finset.mem_Icc] at *; omega)
    (by intro j hj; simp only [Finset.mem_Icc] at *; omega) (by intro k _; omega) ?_
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  rw [transform, ite_eq_right (by omega), ← Nat.cast_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ j), show n - (j - 1) - 1 = n - j by omega]

def Recurs (h : ℕ → ℚ) : Prop := ∀ n : ℕ, 2 ≤ n → h n = 4 * (n : ℚ) * rhs h n

private theorem high_coeff (h : ℕ → ℚ) (n : ℕ) (hn : 2 ≤ n) (h₀ : h 0 = 1) :
    coeff n (mk (transform h) * mk h) = coeff n (X * derivative (R := ℚ) (mk h)) ↔
      h n = 4 * (n : ℚ) * rhs h n := by
  have hd : coeff n (X * derivative (R := ℚ) (mk h)) = h n * n := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, Nat.cast_succ]
  rw [convolution h n hn h₀, hd]
  have hpos : (0 : ℚ) < n := by positivity
  field_simp
  constructor <;> intro he <;> linarith

theorem isSequence_iff (h : ℕ → ℚ) (h₀ : h 0 = 1) (h₁ : h 1 = 1) :
    IsSequence (transform h) ↔ Recurs h := by
  rw [IsSequence, recover h h₀ h₁]
  constructor
  · rintro ⟨_, _, hmul⟩ n hn
    exact (high_coeff h n hn h₀).mp (congrArg (coeff n) hmul)
  · intro hr
    refine ⟨by simp [transform], by simp [transform], PowerSeries.ext fun n => ?_⟩
    by_cases hn : 2 ≤ n
    · exact (high_coeff h n hn h₀).mpr (hr n hn)
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp [transform]
    · rw [show (1 : ℕ) = 0+1 by rfl, coeff_succ_X_mul, coeff_derivative, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (mk (transform h)) * coeff j (mk h))]
      norm_num [Finset.sum_range_succ, transform, h₀, h₁]

noncomputable def canonical (n : ℕ) : ℚ := Hanna.a 4 n

theorem canonical_recurs : Recurs canonical := by
  intro n hn
  simpa only [canonical, rhs, Nat.cast_ofNat] using Hanna.a_rec 4 n (by decide) hn

theorem exists_sequence : IsSequence (transform canonical) := by
  exact (isSequence_iff canonical (by simp [canonical, Hanna.a_zero])
    (by simp [canonical, Hanna.a_one])).mpr canonical_recurs

theorem unique_sequence (A : ℕ → ℚ) (ha : IsSequence A) : A = transform canonical := by
  have hrec : Recurs (auxiliary A) := by
    apply (isSequence_iff _ (by simp [auxiliary]) (by simp [auxiliary])).mp
    rwa [recover_input A ha.1 ha.2.1]
  have heq : auxiliary A = canonical := by
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 2 ≤ n
      · rw [hrec n hn, canonical_recurs n hn, rhs, rhs, ih (n-1) (by omega)]
        congr 2
        refine Finset.sum_congr rfl ?_
        intro j hj
        obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
        rw [ih (j+1) (by omega), ih (n-j-1) (by omega)]
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
        simp [canonical, auxiliary, Hanna.a_zero, Hanna.a_one]
  rw [← heq, recover_input A ha.1 ha.2.1]

end HannaLog
