import Target
import Mathlib

open Polynomial Matrix

private noncomputable def cU : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | r + 2 => X * cU (r + 1) - cU r

private noncomputable def uNeg (r : ℕ) : ℤ[X] := (cU r).comp (-X)

private lemma uNeg_zero : uNeg 0 = 1 := by simp [uNeg, cU]
private lemma uNeg_one : uNeg 1 = -X := by simp [uNeg, cU]
private lemma uNeg_succ_succ (r : ℕ) : uNeg (r + 2) = -X * uNeg (r + 1) - uNeg r := by
  simp [uNeg, cU]

private lemma cU_natDegree (r : ℕ) : (cU r).natDegree = r ∧ (cU r).leadingCoeff = 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [cU]
    | 1 => simp [cU]
    | r + 2 =>
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      have hne1 : cU (r + 1) ≠ 0 := by
        intro h; rw [h, leadingCoeff_zero] at h1; exact one_ne_zero h1.2.symm
      have hmul_deg : (X * cU (r + 1)).natDegree = r + 2 := by
        rw [natDegree_mul X_ne_zero hne1, natDegree_X, h1.1]; omega
      have hmul_lc : (X * cU (r + 1)).leadingCoeff = 1 := by
        rw [leadingCoeff_mul, leadingCoeff_X, h1.2, one_mul]
      have hlt : (cU r).natDegree < (X * cU (r + 1)).natDegree := by omega
      refine ⟨?_, ?_⟩
      · rw [cU, natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
      · rw [cU, leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hmul_lc]

private lemma uNeg_ne_zero (r : ℕ) : uNeg r ≠ 0 := by
  intro h
  have h1 := cU_natDegree r
  have hcomp : (uNeg r).comp (-X) = cU r := by
    rw [uNeg, comp_assoc]; simp
  rw [h, zero_comp] at hcomp
  have : (cU r).leadingCoeff = 0 := by rw [← hcomp, leadingCoeff_zero]
  rw [h1.2] at this
  exact one_ne_zero this

private lemma cU_add_eq (a b : ℕ) :
    cU (a + b + 1) = cU a * cU (b + 1) - (if a = 0 then 0 else cU (a - 1)) * cU b := by
  induction a generalizing b with
  | zero => simp [cU]
  | succ a ih =>
    cases a with
    | zero =>
      simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self]
      rw [show 1 + b + 1 = b + 2 by omega, cU, cU, cU]
      ring
    | succ m =>
      have h1 := ih (b + 1)
      have heq1 : m + 1 + (b + 1) + 1 = m + 1 + 1 + b + 1 := by omega
      rw [← heq1, h1]
      have hcm : cU (m + 2) = X * cU (m + 1) - cU m := rfl
      have hcb : cU (b + 2) = X * cU (b + 1) - cU b := rfl
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 ⊢
      rw [hcm, hcb]
      ring

private lemma lucas_eq_cU (r : ℕ) :
    CiglerConjecture14.lucas (r + 1) = cU (r + 1) - (if r = 0 then 0 else cU (r - 1)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [CiglerConjecture14.lucas, cU]
    | 1 => simp [CiglerConjecture14.lucas, cU]; ring
    | r + 2 =>
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 ⊢
      rw [CiglerConjecture14.lucas, h1, h0]
      have hA : cU (r + 3) = X * cU (r + 2) - cU (r + 1) := rfl
      have hB : cU (r + 1) = X * cU r - (if r = 0 then 0 else cU (r - 1)) := by
        cases r with
        | zero => simp [cU]
        | succ m => rfl
      rw [hA]
      cases r with
      | zero => simp [cU] at hA ⊢; ring
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hB ⊢
        rw [show m + 1 + 2 - 1 = m + 1 + 1 by omega]
        linear_combination hB

private lemma cU_add_cU_sub (r m : ℕ) (hm : r ≤ m) :
    cU (m + r) + cU (m - r) = CiglerConjecture14.lucas r * cU m := by
  induction r using Nat.strong_induction_on generalizing m with
  | h r ih =>
    match r with
    | 0 => simp [CiglerConjecture14.lucas]; ring
    | 1 =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [CiglerConjecture14.lucas, Nat.add_sub_cancel]
        have h1 : cU (m' + 2) = X * cU (m' + 1) - cU m' := rfl
        rw [show m' + 1 + 1 = m' + 2 by omega, h1]
        ring
    | r + 2 =>
      have h0 := ih r (by omega) m (by omega)
      have hmid := ih (r + 1) (by omega) m (by omega)
      have hstep1 : cU (m + (r + 2)) + cU (m + r) = X * cU (m + (r + 1)) := by
        have : cU (m + r + 2) = X * cU (m + r + 1) - cU (m + r) := rfl
        rw [show m + (r + 2) = m + r + 2 by omega, show m + (r + 1) = m + r + 1 by omega, this]
        ring
      have hstep2 : cU (m - r) + cU (m - (r + 2)) = X * cU (m - (r + 1)) := by
        have : cU ((m - (r + 2)) + 2) = X * cU ((m - (r + 2)) + 1) - cU (m - (r + 2)) := rfl
        rw [show m - r = (m - (r + 2)) + 2 by omega, show m - (r + 1) = (m - (r + 2)) + 1 by omega, this]
        ring
      have hL : CiglerConjecture14.lucas (r + 2) =
          X * CiglerConjecture14.lucas (r + 1) - CiglerConjecture14.lucas r := rfl
      rw [hL]
      linear_combination hstep1 + hstep2 - h0 + X * hmid

private lemma cU_shift_eq_fib (k n : ℕ) :
    cU ((k + 1) * n + k) = cU k * CiglerConjecture14.fib k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [CiglerConjecture14.fib]
    | 1 =>
      simp only [mul_one, CiglerConjecture14.fib]
      rw [lucas_eq_cU k]
      have h2 := cU_add_eq k k
      rw [show k + 1 + k = k + k + 1 by omega, h2]
      ring
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hle : k + 1 ≤ (k + 1) * (n + 1) + k := by nlinarith
      have hrec := cU_add_cU_sub (k + 1) ((k + 1) * (n + 1) + k) hle
      have hA : (k + 1) * (n + 1) + k + (k + 1) = (k + 1) * (n + 2) + k := by ring
      have hB : (k + 1) * (n + 1) + k - (k + 1) = (k + 1) * n + k := by
        rw [mul_add, mul_one]; omega
      rw [hA, hB, h1, h0] at hrec
      rw [CiglerConjecture14.fib]
      linear_combination hrec

private lemma cU_comp_negX (r : ℕ) : (cU r).comp (-X) = (-1 : ℤ[X]) ^ r * cU r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [cU]
    | 1 => simp [cU]
    | r + 2 =>
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      rw [cU, sub_comp, mul_comp, X_comp, h1, h0, pow_succ, pow_succ]
      ring

private lemma uNeg_shift_eq_fib (k n : ℕ) :
    uNeg ((k + 1) * n + k) = (-1 : ℤ[X]) ^ ((k + 1) * n) * uNeg k * CiglerConjecture14.fib k n := by
  unfold uNeg
  rw [cU_comp_negX, cU_comp_negX, cU_shift_eq_fib, pow_add]
  ring

-- Operator machinery: Bop, Aop, Uop, Lcoeff, Gentry
private noncomputable def Bop (v : ℕ → ℤ[X]) (i : ℕ) : ℤ[X] :=
  (if i = 0 then 0 else v (i - 1)) + v (i + 1)

private noncomputable def Aop (v : ℕ → ℤ[X]) (i : ℕ) : ℤ[X] :=
  Bop v i + X * v i

private noncomputable def Uop : ℕ → (ℕ → ℤ[X]) → (ℕ → ℤ[X])
  | 0, v => v
  | 1, v => Bop v
  | k + 2, v => fun i => Bop (Uop (k + 1) v) i - Uop k v i

private noncomputable def eVec (j : ℕ) : ℕ → ℤ[X] :=
  fun i => if i = j then 1 else 0

private lemma Bop_add (u v : ℕ → ℤ[X]) (i : ℕ) :
    Bop (fun j => u j + v j) i = Bop u i + Bop v i := by
  unfold Bop; split_ifs <;> ring

private lemma Bop_sub (u v : ℕ → ℤ[X]) (i : ℕ) :
    Bop (fun j => u j - v j) i = Bop u i - Bop v i := by
  unfold Bop; split_ifs <;> ring

private lemma Bop_smul (c : ℤ[X]) (v : ℕ → ℤ[X]) (i : ℕ) :
    Bop (fun j => c * v j) i = c * Bop v i := by
  unfold Bop; split_ifs <;> ring

private lemma Bop_zero (i : ℕ) : Bop (fun _ => 0) i = 0 := by
  unfold Bop; split_ifs <;> simp

private lemma Aop_add (u v : ℕ → ℤ[X]) (i : ℕ) :
    Aop (fun j => u j + v j) i = Aop u i + Aop v i := by
  unfold Aop; rw [Bop_add]; ring

private lemma Aop_smul (c : ℤ[X]) (v : ℕ → ℤ[X]) (i : ℕ) :
    Aop (fun j => c * v j) i = c * Aop v i := by
  unfold Aop; rw [Bop_smul]; ring

private lemma Aop_zero (i : ℕ) : Aop (fun _ => 0) i = 0 := by
  unfold Aop; rw [Bop_zero]; simp

private lemma Aop_Bop_comm (v : ℕ → ℤ[X]) (i : ℕ) :
    Aop (Bop v) i = Bop (Aop v) i := by
  unfold Aop; rw [Bop_add, Bop_smul]

private lemma Uop_add (k : ℕ) (u v : ℕ → ℤ[X]) (i : ℕ) :
    Uop k (fun j => u j + v j) i = Uop k u i + Uop k v i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact Bop_add u v i
    | k + 2 =>
      change Bop (Uop (k + 1) (fun j => u j + v j)) i - Uop k (fun j => u j + v j) i = _
      have h1 : Uop (k + 1) (fun j => u j + v j) = fun j => Uop (k + 1) u j + Uop (k + 1) v j :=
        funext fun j => ih (k + 1) (by omega) j
      rw [h1, Bop_add, ih k (by omega) i]
      change _ = (Bop (Uop (k + 1) u) i - Uop k u i) + (Bop (Uop (k + 1) v) i - Uop k v i)
      ring

private lemma Uop_smul (k : ℕ) (c : ℤ[X]) (v : ℕ → ℤ[X]) (i : ℕ) :
    Uop k (fun j => c * v j) i = c * Uop k v i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact Bop_smul c v i
    | k + 2 =>
      change Bop (Uop (k + 1) (fun j => c * v j)) i - Uop k (fun j => c * v j) i = _
      have h1 : Uop (k + 1) (fun j => c * v j) = fun j => c * Uop (k + 1) v j :=
        funext fun j => ih (k + 1) (by omega) j
      rw [h1, Bop_smul, ih k (by omega) i]
      change _ = c * (Bop (Uop (k + 1) v) i - Uop k v i)
      ring

private lemma Uop_zero (k : ℕ) (i : ℕ) : Uop k (fun _ => 0) i = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact Bop_zero i
    | k + 2 =>
      change Bop (Uop (k + 1) (fun _ => 0)) i - Uop k (fun _ => 0) i = 0
      have h1 : Uop (k + 1) (fun _ => 0) = fun _ => 0 := funext fun j => ih (k + 1) (by omega) j
      rw [h1, Bop_zero, ih k (by omega) i, sub_self]

private lemma Aop_Uop_comm (k : ℕ) (v : ℕ → ℤ[X]) (i : ℕ) :
    Aop (Uop k v) i = Uop k (Aop v) i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact Aop_Bop_comm v i
    | k + 2 =>
      change Aop (fun j => Bop (Uop (k + 1) v) j - Uop k v j) i =
        Bop (Uop (k + 1) (Aop v)) i - Uop k (Aop v) i
      have hsub : ∀ u w : ℕ → ℤ[X], Aop (fun j => u j - w j) i = Aop u i - Aop w i := by
        intro u w; unfold Aop; rw [Bop_sub]; ring
      rw [hsub, Aop_Bop_comm, ih k (by omega) i]
      have h1 : Aop (Uop (k + 1) v) = Uop (k + 1) (Aop v) := funext fun j => ih (k + 1) (by omega) j
      rw [h1]

private lemma Uop_Bop_comm (k : ℕ) (v : ℕ → ℤ[X]) (i : ℕ) :
    Bop (Uop k v) i = Uop k (Bop v) i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      change Bop (fun j => Bop (Uop (k + 1) v) j - Uop k v j) i =
        Bop (Uop (k + 1) (Bop v)) i - Uop k (Bop v) i
      rw [Bop_sub, ih k (by omega) i]
      have h1 : Bop (Uop (k + 1) v) = Uop (k + 1) (Bop v) := funext fun j => ih (k + 1) (by omega) j
      rw [h1]

private lemma Uop_Uop_comm (k m : ℕ) (v : ℕ → ℤ[X]) (i : ℕ) :
    Uop k (Uop m v) i = Uop m (Uop k v) i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => exact Uop_Bop_comm m v i
    | k + 2 =>
      change Bop (Uop (k + 1) (Uop m v)) i - Uop k (Uop m v) i =
        Uop m (fun j => Bop (Uop (k + 1) v) j - Uop k v j) i
      have h1 : Uop (k + 1) (Uop m v) = Uop m (Uop (k + 1) v) :=
        funext fun j => ih (k + 1) (by omega) j
      rw [h1, Uop_Bop_comm, ih k (by omega) i]
      have hsub : ∀ u w : ℕ → ℤ[X], Uop m (fun j => u j - w j) i = Uop m u i - Uop m w i := by
        intro u w
        have : (fun j => u j - w j) = (fun j => u j + (-1) * w j) := by funext j; ring
        rw [this, Uop_add, Uop_smul]; ring
      rw [hsub]

private lemma Bop_eVec_gt (j i : ℕ) (h : i + 1 < j) : Bop (eVec j) i = 0 := by
  unfold Bop eVec
  by_cases hi : i = 0
  · subst hi; simp [show (1 : ℕ) ≠ j by omega]
  · simp [hi, show i - 1 ≠ j by omega, show i + 1 ≠ j by omega]

private lemma Bop_eVec_eq (i : ℕ) : Bop (eVec (i + 1)) i = 1 := by
  unfold Bop eVec
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, show i - 1 ≠ i + 1 by omega]

private lemma Uop_eVec_gt (k j i : ℕ) (h : i + k < j) : Uop k (eVec j) i = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => unfold Uop eVec; simp [show i ≠ j by omega]
    | 1 => exact Bop_eVec_gt j i h
    | k + 2 =>
      change Bop (Uop (k + 1) (eVec j)) i - Uop k (eVec j) i = 0
      unfold Bop
      have h1 : Uop (k + 1) (eVec j) (i + 1) = 0 := ih (k + 1) (by omega) (i + 1) (by omega)
      have h2 : Uop k (eVec j) i = 0 := ih k (by omega) i (by omega)
      split_ifs with hi
      · rw [h1, h2]; simp
      · have h3 : Uop (k + 1) (eVec j) (i - 1) = 0 := ih (k + 1) (by omega) (i - 1) (by omega)
        rw [h3, h1, h2]; simp

private lemma Uop_eVec_eq (k i : ℕ) : Uop k (eVec (i + k)) i = 1 := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => simp [Uop, eVec]
    | 1 => exact Bop_eVec_eq i
    | k + 2 =>
      change Bop (Uop (k + 1) (eVec (i + (k + 2)))) i - Uop k (eVec (i + (k + 2))) i = 1
      unfold Bop
      have h1 : Uop (k + 1) (eVec (i + (k + 2))) (i + 1) = 1 := by
        rw [show i + (k + 2) = (i + 1) + (k + 1) by omega]
        exact ih (k + 1) (by omega) (i + 1)
      have h2 : Uop k (eVec (i + (k + 2))) i = 0 := Uop_eVec_gt k _ i (by omega)
      split_ifs with hi
      · rw [h1, h2]; simp
      · have h3 : Uop (k + 1) (eVec (i + (k + 2))) (i - 1) = 0 := Uop_eVec_gt (k + 1) _ (i - 1) (by omega)
        rw [h3, h1, h2]; simp

private lemma Aop_Aop_Uop_eVec_gt (k j i : ℕ) (h : i + k + 2 < j) :
    Aop (Aop (Uop k (eVec j))) i = 0 := by
  unfold Aop Bop
  have h0 : Uop k (eVec j) i = 0 := Uop_eVec_gt k j i (by omega)
  have h1 : Uop k (eVec j) (i + 1) = 0 := Uop_eVec_gt k j (i + 1) (by omega)
  have h2 : Uop k (eVec j) (i + 2) = 0 := Uop_eVec_gt k j (i + 2) (by omega)
  by_cases hi : i = 0
  · subst hi; simp [h0, h1, h2]
  · have hm1 : Uop k (eVec j) (i - 1) = 0 := Uop_eVec_gt k j (i - 1) (by omega)
    have hsub1 : i - 1 + 1 = i := by omega
    by_cases hi1 : i - 1 = 0
    · have hi_eq : i = 1 := by omega
      subst hi_eq; simp only [Nat.sub_self] at hm1; simp [h0, h1, h2, hm1]
    · have hm2 : Uop k (eVec j) (i - 1 - 1) = 0 := Uop_eVec_gt k j (i - 1 - 1) (by omega)
      simp [hi, hi1, hsub1, h0, h1, h2, hm1, hm2]

private lemma Aop_Aop_Uop_eVec_eq (k i : ℕ) :
    Aop (Aop (Uop k (eVec (i + k + 2)))) i = 1 := by
  unfold Aop Bop
  have h0 : Uop k (eVec (i + k + 2)) i = 0 := Uop_eVec_gt k _ i (by omega)
  have h1 : Uop k (eVec (i + k + 2)) (i + 1) = 0 := Uop_eVec_gt k _ (i + 1) (by omega)
  have h2 : Uop k (eVec (i + k + 2)) (i + 2) = 1 := by
    rw [show i + k + 2 = (i + 2) + k by omega]; exact Uop_eVec_eq k (i + 2)
  by_cases hi : i = 0
  · subst hi
    simp only [Nat.zero_add] at h0 h1 h2 ⊢
    simp [h0, h1, h2]
  · have hm1 : Uop k (eVec (i + k + 2)) (i - 1) = 0 := Uop_eVec_gt k _ (i - 1) (by omega)
    have hsub1 : i - 1 + 1 = i := by omega
    by_cases hi1 : i - 1 = 0
    · have hi_eq : i = 1 := by omega
      subst hi_eq; simp only [Nat.sub_self] at hm1; simp [h0, h1, h2, hm1]
    · have hm2 : Uop k (eVec (i + k + 2)) (i - 1 - 1) = 0 := Uop_eVec_gt k _ (i - 1 - 1) (by omega)
      simp [hi, hi1, hsub1, h0, h1, h2, hm1, hm2]

private noncomputable def Gentry (k i j : ℕ) : ℤ[X] :=
  Aop (Aop (Uop k (eVec j))) i

private lemma op_apply_eq_sum (k i N : ℕ) (hN : i + k + 2 < N) (v : ℕ → ℤ[X]) :
    Aop (Aop (Uop k v)) i = ∑ j ∈ Finset.range N, Gentry k i j * v j := by
  have htrunc : ∀ (m : ℕ) (u w : ℕ → ℤ[X]) (p : ℕ),
      (∀ t ≤ p + m, u t = w t) → Uop m u p = Uop m w p := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u w p h
      match m with
      | 0 => exact h p (by omega)
      | 1 =>
        unfold Uop Bop
        split_ifs with hp
        · rw [h (p + 1) (by omega)]
        · rw [h (p - 1) (by omega), h (p + 1) (by omega)]
      | m + 2 =>
        change Bop (Uop (m + 1) u) p - Uop m u p = Bop (Uop (m + 1) w) p - Uop m w p
        have hA : Uop m u p = Uop m w p := ih m (by omega) u w p (fun t ht => h t (by omega))
        have hB : Bop (Uop (m + 1) u) p = Bop (Uop (m + 1) w) p := by
          unfold Bop
          split_ifs with hp
          · rw [ih (m + 1) (by omega) u w (p + 1) (fun t ht => h t (by omega))]
          · rw [ih (m + 1) (by omega) u w (p - 1) (fun t ht => h t (by omega)),
                ih (m + 1) (by omega) u w (p + 1) (fun t ht => h t (by omega))]
        rw [hA, hB]
  let vTrunc : ℕ → ℤ[X] := fun t => ∑ j ∈ Finset.range N, v j * eVec j t
  have hvEq : ∀ t ≤ i + k + 2, v t = vTrunc t := by
    intro t ht
    simp only [vTrunc, eVec]
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hjt; simp [Ne.symm hjt]
    · intro ht'; exact absurd (Finset.mem_range.2 (by omega)) ht'
  have hAA : Aop (Aop (Uop k v)) i = Aop (Aop (Uop k vTrunc)) i := by
    unfold Aop Bop
    have h0 : Uop k v i = Uop k vTrunc i := htrunc k v vTrunc i (fun t ht => hvEq t (by omega))
    have h1 : Uop k v (i + 1) = Uop k vTrunc (i + 1) := htrunc k v vTrunc (i + 1) (fun t ht => hvEq t (by omega))
    have h2 : Uop k v (i + 2) = Uop k vTrunc (i + 2) := htrunc k v vTrunc (i + 2) (fun t ht => hvEq t (by omega))
    by_cases hi : i = 0
    · subst hi; simp [h0, h1, h2]
    · have hm1 : Uop k v (i - 1) = Uop k vTrunc (i - 1) := htrunc k v vTrunc (i - 1) (fun t ht => hvEq t (by omega))
      have hsub1 : i - 1 + 1 = i := by omega
      by_cases hi1 : i - 1 = 0
      · have hi_eq : i = 1 := by omega
        subst hi_eq; simp only [Nat.sub_self] at hm1; simp [h0, h1, h2, hm1]
      · have hm2 : Uop k v (i - 1 - 1) = Uop k vTrunc (i - 1 - 1) :=
          htrunc k v vTrunc (i - 1 - 1) (fun t ht => hvEq t (by omega))
        simp [hi, hi1, hsub1, h0, h1, h2, hm1, hm2]
  rw [hAA]
  have hlin : ∀ (S : Finset ℕ),
      Aop (Aop (Uop k (fun t => ∑ j ∈ S, v j * eVec j t))) i =
        ∑ j ∈ S, Gentry k i j * v j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : Uop k (fun _ => (0 : ℤ[X])) = fun _ => 0 := funext fun t => Uop_zero k t
      have h1 : Aop (fun _ => (0 : ℤ[X])) = fun _ => 0 := funext fun t => Aop_zero t
      rw [h0, h1, Aop_zero]
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 : Uop k (fun t => v a * eVec a t + ∑ j ∈ S, v j * eVec j t) =
          fun t => v a * Uop k (eVec a) t + Uop k (fun t => ∑ j ∈ S, v j * eVec j t) t := by
        funext t; rw [Uop_add, Uop_smul]
      rw [h1]
      have h2 : Aop (fun t => v a * Uop k (eVec a) t + Uop k (fun t => ∑ j ∈ S, v j * eVec j t) t) =
          fun t => v a * Aop (Uop k (eVec a)) t + Aop (Uop k (fun t => ∑ j ∈ S, v j * eVec j t)) t := by
        funext t; rw [Aop_add, Aop_smul]
      rw [h2, Aop_add, Aop_smul, ih]
      unfold Gentry; ring
  exact hlin (Finset.range N)

-- Symmetry of Bop, Aop, Uop on finitely supported sequences
private lemma Bop_symm (M : ℕ) (u v : ℕ → ℤ[X])
    (hu : ∀ t ≥ M, u t = 0) (hv : ∀ t ≥ M, v t = 0) :
    ∑ t ∈ Finset.range M, Bop u t * v t = ∑ t ∈ Finset.range M, u t * Bop v t := by
  cases M with
  | zero => simp
  | succ N =>
    have h1 : ∑ t ∈ Finset.range (N + 1), (if t = 0 then 0 else u (t - 1)) * v t =
        ∑ t ∈ Finset.range N, u t * v (t + 1) := by
      rw [Finset.sum_range_succ']; simp
    have h2 : ∑ t ∈ Finset.range (N + 1), u t * (if t = 0 then 0 else v (t - 1)) =
        ∑ t ∈ Finset.range N, u (t + 1) * v t := by
      rw [Finset.sum_range_succ']; simp
    have h3 : ∑ t ∈ Finset.range (N + 1), u (t + 1) * v t = ∑ t ∈ Finset.range N, u (t + 1) * v t := by
      rw [Finset.sum_range_succ, hu (N + 1) (by omega), zero_mul, add_zero]
    have h4 : ∑ t ∈ Finset.range (N + 1), u t * v (t + 1) = ∑ t ∈ Finset.range N, u t * v (t + 1) := by
      rw [Finset.sum_range_succ, hv (N + 1) (by omega), mul_zero, add_zero]
    have hL : ∑ t ∈ Finset.range (N + 1), Bop u t * v t =
        (∑ t ∈ Finset.range (N + 1), (if t = 0 then 0 else u (t - 1)) * v t) +
        (∑ t ∈ Finset.range (N + 1), u (t + 1) * v t) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; unfold Bop; ring
    have hR : ∑ t ∈ Finset.range (N + 1), u t * Bop v t =
        (∑ t ∈ Finset.range (N + 1), u t * (if t = 0 then 0 else v (t - 1))) +
        (∑ t ∈ Finset.range (N + 1), u t * v (t + 1)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; unfold Bop; ring
    rw [hL, hR, h1, h2, h3, h4, add_comm]

private lemma Uop_support (m N : ℕ) (v : ℕ → ℤ[X]) (hv : ∀ t ≥ N, v t = 0) :
    ∀ t ≥ N + m, Uop m v t = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t ht
    match m with
    | 0 => exact hv t (by omega)
    | 1 =>
      unfold Uop Bop
      have h1 : v (t + 1) = 0 := hv (t + 1) (by omega)
      split_ifs with h0
      · rw [h1, zero_add]
      · rw [hv (t - 1) (by omega), h1, add_zero]
    | m + 2 =>
      change Bop (Uop (m + 1) v) t - Uop m v t = 0
      unfold Bop
      have h1 : Uop (m + 1) v (t + 1) = 0 := ih (m + 1) (by omega) (t + 1) (by omega)
      have h2 : Uop m v t = 0 := ih m (by omega) t (by omega)
      split_ifs with h0
      · rw [h1, h2]; simp
      · rw [ih (m + 1) (by omega) (t - 1) (by omega), h1, h2]; simp

private lemma Aop_support (N : ℕ) (v : ℕ → ℤ[X]) (hv : ∀ t ≥ N, v t = 0) :
    ∀ t ≥ N + 1, Aop v t = 0 := by
  intro t ht
  unfold Aop
  have hB : Bop v t = 0 := Uop_support 1 N v hv t (by omega)
  rw [hB, hv t (by omega), mul_zero, add_zero]

private lemma Uop_symm (m M : ℕ) (u v : ℕ → ℤ[X])
    (hu : ∀ t ≥ M - m, u t = 0) (hv : ∀ t ≥ M - m, v t = 0) (hM : m ≤ M) :
    ∑ t ∈ Finset.range M, Uop m u t * v t = ∑ t ∈ Finset.range M, u t * Uop m v t := by
  induction m using Nat.strong_induction_on generalizing u v with
  | h m ih =>
    match m with
    | 0 => rfl
    | 1 => exact Bop_symm M u v (fun t ht => hu t (by omega)) (fun t ht => hv t (by omega))
    | m + 2 =>
      have hsubL : ∑ t ∈ Finset.range M, Uop (m + 2) u t * v t =
          (∑ t ∈ Finset.range M, Bop (Uop (m + 1) u) t * v t) -
          (∑ t ∈ Finset.range M, Uop m u t * v t) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro t _
        change (Bop (Uop (m + 1) u) t - Uop m u t) * v t = _; ring
      have hsubR : ∑ t ∈ Finset.range M, u t * Uop (m + 2) v t =
          (∑ t ∈ Finset.range M, u t * Bop (Uop (m + 1) v) t) -
          (∑ t ∈ Finset.range M, u t * Uop m v t) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro t _
        change u t * (Bop (Uop (m + 1) v) t - Uop m v t) = _; ring
      rw [hsubL, hsubR]
      have h0 := ih m (by omega) u v (fun t ht => hu t (by omega)) (fun t ht => hv t (by omega)) (by omega)
      have hB1 := Bop_symm M (Uop (m + 1) u) v
        (fun t ht => Uop_support (m + 1) (M - (m + 2)) u hu t (by omega))
        (fun t ht => hv t (by omega))
      have hU1 := ih (m + 1) (by omega) u (Bop v)
        (fun t ht => hu t (by omega))
        (fun t ht => Uop_support 1 (M - (m + 2)) v hv t (by omega)) (by omega)
      have hcomm : ∑ t ∈ Finset.range M, u t * Uop (m + 1) (Bop v) t =
          ∑ t ∈ Finset.range M, u t * Bop (Uop (m + 1) v) t := by
        apply Finset.sum_congr rfl; intro t _; rw [Uop_Bop_comm]
      rw [hB1, hU1, hcomm, h0]

private lemma Uop_eVec_zero (k : ℕ) : Uop k (eVec 0) = eVec k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      funext i; unfold Uop Bop eVec
      cases i with
      | zero => simp
      | succ i' => cases i' <;> simp
    | k + 2 =>
      funext i
      change Bop (Uop (k + 1) (eVec 0)) i - Uop k (eVec 0) i = eVec (k + 2) i
      rw [ih (k + 1) (by omega), ih k (by omega)]
      unfold Bop eVec
      by_cases hi : i = 0
      · subst hi; cases k <;> simp
      · by_cases h1 : i - 1 = k + 1
        · have hi2 : i = k + 2 := by omega
          subst hi2; simp [show k + 3 ≠ k + 1 by omega, show k + 2 ≠ k by omega]
        · by_cases h2 : i + 1 = k + 1
          · have hi0 : i = k := by omega
            subst hi0; simp [hi, show k - 1 ≠ k + 1 by omega, show k ≠ k + 2 by omega]
          · simp [hi, h1, h2, show i ≠ k by omega, show i ≠ k + 2 by omega]

private lemma Uop_Aop_Aop_symm (k i j : ℕ) :
    Uop i (Aop (Aop (eVec j))) k = Aop (Aop (Uop k (eVec j))) i := by
  set M := i + j + k + 10
  have he : ∀ (a : ℕ) (w : ℕ → ℤ[X]), a < M → ∑ t ∈ Finset.range M, eVec a t * w t = w a := by
    intro a w ha
    rw [Finset.sum_eq_single a]
    · simp [eVec]
    · intro t _ hta; simp [eVec, hta]
    · intro ha'; exact absurd (Finset.mem_range.2 ha) ha'
  have h1 : Uop i (Aop (Aop (eVec j))) k =
      ∑ t ∈ Finset.range M, Uop k (eVec 0) t * Uop i (Aop (Aop (eVec j))) t := by
    rw [Uop_eVec_zero, he k _ (by omega)]
  have h2 : Aop (Aop (Uop k (eVec j))) i =
      ∑ t ∈ Finset.range M, Uop i (eVec 0) t * Aop (Aop (Uop k (eVec j))) t := by
    rw [Uop_eVec_zero, he i _ (by omega)]
  rw [h1, h2]
  have hsupp0 : ∀ t ≥ 1, eVec 0 t = 0 := by intro t ht; unfold eVec; simp [show t ≠ 0 by omega]
  have hsuppj : ∀ t ≥ j + 1, eVec j t = 0 := by intro t ht; unfold eVec; simp [show t ≠ j by omega]
  have hAAj : ∀ t ≥ j + 3, Aop (Aop (eVec j)) t = 0 :=
    fun t ht => Aop_support (j + 2) _ (Aop_support (j + 1) _ hsuppj) t (by omega)
  have hUAAj : ∀ t ≥ j + 3 + i, Uop i (Aop (Aop (eVec j))) t = 0 :=
    fun t ht => Uop_support i (j + 3) _ hAAj t (by omega)
  have hstep1 := Uop_symm k M (eVec 0) (Uop i (Aop (Aop (eVec j))))
    (fun t ht => hsupp0 t (by omega)) (fun t ht => hUAAj t (by omega)) (by omega)
  have hUk : ∀ t ≥ j + k + 1, Uop k (eVec j) t = 0 :=
    fun t ht => Uop_support k (j + 1) _ hsuppj t (by omega)
  have hAAUk : ∀ t ≥ j + k + 3, Aop (Aop (Uop k (eVec j))) t = 0 :=
    fun t ht => Aop_support (j + k + 2) _ (Aop_support (j + k + 1) _ hUk) t (by omega)
  have hstep2 := Uop_symm i M (eVec 0) (Aop (Aop (Uop k (eVec j))))
    (fun t ht => hsupp0 t (by omega)) (fun t ht => hAAUk t (by omega)) (by omega)
  rw [hstep1, hstep2]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [Uop_Uop_comm k i]
  have hc : ∀ w : ℕ → ℤ[X], Uop k (Aop (Aop w)) = Aop (Aop (Uop k w)) := by
    intro w
    have hA1 : Uop k (Aop w) = Aop (Uop k w) := funext fun r => (Aop_Uop_comm k w r).symm
    have hA2 : Uop k (Aop (Aop w)) = Aop (Uop k (Aop w)) := funext fun r => (Aop_Uop_comm k (Aop w) r).symm
    rw [hA2, hA1]
  rw [hc]

private noncomputable def Lcoeff : ℕ → ℕ → ℤ[X]
  | 0, j => if j = 0 then 1 else 0
  | 1, j => if j = 0 then -X else if j = 1 then 1 else 0
  | i + 2, j => (if j = 0 then 0 else Lcoeff (i + 1) (j - 1)) - X * Lcoeff (i + 1) j - Lcoeff i j

private lemma Lcoeff_gt (i j : ℕ) (h : i < j) : Lcoeff i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    match i with
    | 0 => simp [Lcoeff, show j ≠ 0 by omega]
    | 1 => simp [Lcoeff, show j ≠ 0 by omega, show j ≠ 1 by omega]
    | i + 2 =>
      rw [Lcoeff]
      have h1 := ih (i + 1) (by omega) j (by omega)
      have h0 := ih i (by omega) j (by omega)
      have h2 : j ≠ 0 → Lcoeff (i + 1) (j - 1) = 0 := fun _ => ih (i + 1) (by omega) (j - 1) (by omega)
      split_ifs with hj
      · omega
      · rw [h2 hj, h1, h0]; ring

private lemma Lcoeff_diag (i : ℕ) : Lcoeff i i = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [Lcoeff]
    | 1 => simp [Lcoeff]
    | i + 2 =>
      rw [Lcoeff]
      have h1 := Lcoeff_gt (i + 1) (i + 2) (by omega)
      have h0 := Lcoeff_gt i (i + 2) (by omega)
      have hsub : i + 2 - 1 = i + 1 := by omega
      simp [hsub, ih (i + 1) (by omega), h1, h0]

private noncomputable def AopPow : ℕ → (ℕ → ℤ[X]) → (ℕ → ℤ[X])
  | 0, v => v
  | r + 1, v => Aop (AopPow r v)

private lemma motzkin_eq_AopPow (r k : ℕ) :
    CiglerConjecture14.motzkin r k = AopPow r (eVec 0) k := by
  induction r generalizing k with
  | zero => simp [CiglerConjecture14.motzkin, AopPow, eVec]
  | succ r ih =>
    rw [CiglerConjecture14.motzkin, AopPow]
    unfold Aop Bop
    split_ifs with hk
    · rw [ih k, ih (k + 1)]; ring
    · rw [ih (k - 1), ih k, ih (k + 1)]; ring

private lemma AopPow_Uop_comm (r k : ℕ) (v : ℕ → ℤ[X]) (i : ℕ) :
    AopPow r (Uop k v) i = Uop k (AopPow r v) i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [AopPow, AopPow]
    have h1 : AopPow r (Uop k v) = Uop k (AopPow r v) := funext fun j => ih j
    rw [h1, Aop_Uop_comm]

private lemma AopPow_add (r s : ℕ) (v : ℕ → ℤ[X]) (i : ℕ) :
    AopPow (r + s) v i = AopPow r (AopPow s v) i := by
  induction r generalizing i with
  | zero => simp [AopPow]
  | succ r ih =>
    rw [Nat.succ_add, AopPow, AopPow]
    have h1 : AopPow (r + s) v = AopPow r (AopPow s v) := funext fun j => ih j
    rw [h1]

private lemma sum_Lcoeff_AopPow (i : ℕ) (v : ℕ → ℤ[X]) (h : ℕ) :
    ∑ a ∈ Finset.range (i + 1), Lcoeff i a * AopPow a v h = Uop i v h := by
  induction i using Nat.strong_induction_on generalizing h with
  | h i ih =>
    match i with
    | 0 => simp [Lcoeff, AopPow, Uop]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Lcoeff, AopPow, Uop, Aop]
    | i + 2 =>
      have hsum1 : ∑ a ∈ Finset.range (i + 3),
          (if a = 0 then 0 else Lcoeff (i + 1) (a - 1)) * AopPow a v h =
          ∑ b ∈ Finset.range (i + 2), Lcoeff (i + 1) b * AopPow (b + 1) v h := by
        rw [Finset.sum_range_succ']; simp
      have hsum2 : ∑ a ∈ Finset.range (i + 3), (X * Lcoeff (i + 1) a) * AopPow a v h =
          X * Uop (i + 1) v h := by
        rw [Finset.sum_range_succ, Lcoeff_gt (i + 1) (i + 2) (by omega)]
        simp only [mul_zero, zero_mul, add_zero]
        have : ∑ a ∈ Finset.range (i + 2), X * Lcoeff (i + 1) a * AopPow a v h =
            X * ∑ a ∈ Finset.range (i + 2), Lcoeff (i + 1) a * AopPow a v h := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        rw [this, ih (i + 1) (by omega) h]
      have hsum3 : ∑ a ∈ Finset.range (i + 3), Lcoeff i a * AopPow a v h = Uop i v h := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Lcoeff_gt i (i + 2) (by omega), Lcoeff_gt i (i + 1) (by omega)]
        simp [ih i (by omega) h]
      have hshift : ∑ b ∈ Finset.range (i + 2), Lcoeff (i + 1) b * AopPow (b + 1) v h =
          Aop (Uop (i + 1) v) h := by
        have hlin : ∀ (S : Finset ℕ),
            Aop (fun t => ∑ b ∈ S, Lcoeff (i + 1) b * AopPow b v t) h =
              ∑ b ∈ S, Lcoeff (i + 1) b * AopPow (b + 1) v h := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [Aop_zero]
          | @insert b S hb ihS =>
            simp only [Finset.sum_insert hb]; rw [Aop_add, Aop_smul, ihS]; rfl
        rw [← hlin (Finset.range (i + 2))]
        have heq : (fun t => ∑ b ∈ Finset.range (i + 2), Lcoeff (i + 1) b * AopPow b v t) =
            Uop (i + 1) v := funext fun t => ih (i + 1) (by omega) t
        rw [heq]
      have hsplit : ∑ a ∈ Finset.range (i + 3), Lcoeff (i + 2) a * AopPow a v h =
          (∑ a ∈ Finset.range (i + 3), (if a = 0 then 0 else Lcoeff (i + 1) (a - 1)) * AopPow a v h) -
          (∑ a ∈ Finset.range (i + 3), (X * Lcoeff (i + 1) a) * AopPow a v h) -
          (∑ a ∈ Finset.range (i + 3), Lcoeff i a * AopPow a v h) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; rw [Lcoeff]; ring
      rw [hsplit, hsum1, hshift, hsum2, hsum3]
      change Bop (Uop (i + 1) v) h + X * Uop (i + 1) v h - X * Uop (i + 1) v h - Uop i v h =
        Bop (Uop (i + 1) v) h - Uop i v h
      ring

private lemma L_mul_H_mul_LT_eq_G (k s : ℕ) (i j : Fin s) :
    ∑ a : Fin s, ∑ b : Fin s,
      Lcoeff i.val a.val * CiglerConjecture14.motzkin (2 + a.val + b.val) k * Lcoeff j.val b.val =
      Gentry k i.val j.val := by
  have h1 : ∀ a : Fin s,
      ∑ b : Fin s, CiglerConjecture14.motzkin (2 + a.val + b.val) k * Lcoeff j.val b.val =
        Uop j.val (AopPow (2 + a.val) (eVec 0)) k := by
    intro a
    rw [Fin.sum_univ_eq_sum_range (fun b => CiglerConjecture14.motzkin (2 + a.val + b) k * Lcoeff j.val b)]
    have hsub : Finset.range (j.val + 1) ⊆ Finset.range s := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [← sum_Lcoeff_AopPow j.val (AopPow (2 + a.val) (eVec 0)) k]
      apply Finset.sum_congr rfl
      intro b _
      rw [motzkin_eq_AopPow, show 2 + a.val + b = b + (2 + a.val) by omega, AopPow_add, mul_comm]
    · intro b hb hbn
      rw [Finset.mem_range] at hb hbn
      rw [Lcoeff_gt j.val b (by omega), mul_zero]
  have h2 : ∑ a : Fin s, ∑ b : Fin s,
      Lcoeff i.val a.val * CiglerConjecture14.motzkin (2 + a.val + b.val) k * Lcoeff j.val b.val =
      ∑ a : Fin s, Lcoeff i.val a.val * Uop j.val (AopPow (2 + a.val) (eVec 0)) k := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← h1 a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun a => Lcoeff i.val a * Uop j.val (AopPow (2 + a) (eVec 0)) k)]
  have hsub : Finset.range (i.val + 1) ⊆ Finset.range s := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have h3 : ∑ a ∈ Finset.range (i.val + 1), Lcoeff i.val a * Uop j.val (AopPow (2 + a) (eVec 0)) k =
        ∑ a ∈ Finset.range (i.val + 1), Lcoeff i.val a * AopPow a (AopPow 2 (eVec j.val)) k := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← AopPow_Uop_comm, Uop_eVec_zero, show 2 + a = a + 2 by omega, AopPow_add]
    rw [h3, sum_Lcoeff_AopPow]
    exact Uop_Aop_Aop_symm k i.val j.val
  · intro a ha han
    rw [Finset.mem_range] at ha han
    rw [Lcoeff_gt i.val a (by omega), zero_mul]

private lemma hankel_eq_det_G (k s : ℕ) :
    CiglerConjecture14.hankel k 2 s = (Matrix.of (fun i j : Fin s => Gentry k i.val j.val)).det := by
  let L : Matrix (Fin s) (Fin s) ℤ[X] := Matrix.of (fun i j => Lcoeff i.val j.val)
  let H : Matrix (Fin s) (Fin s) ℤ[X] := Matrix.of (fun i j => CiglerConjecture14.motzkin (2 + i.val + j.val) k)
  have hLlt : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact Lcoeff_gt i.val j.val hij
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hLlt]
    apply Finset.prod_eq_one
    intro i _
    exact Lcoeff_diag i.val
  have hmul : L * H * Lᵀ = Matrix.of (fun i j : Fin s => Gentry k i.val j.val) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, L, H]
    rw [← L_mul_H_mul_LT_eq_G k s i j]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, one_mul, mul_one] at hdet
  exact hdet

-- Kernel vectors for Aop (Aop (Uop k _)) = 0
private noncomputable def wZ (k r : ℕ) (z : ℤ) : ℤ[X] :=
  if z % (2 * (k + 1) : ℤ) = (r : ℤ) then 1
  else if z % (2 * (k + 1) : ℤ) = (2 * (k + 1) - 2 - r : ℤ) then -1
  else 0

private lemma wZ_neg_one (k r : ℕ) (hr : r < k) : wZ k r (-1) = 0 := by
  unfold wZ
  have hm : (-1 : ℤ) % (2 * ((k : ℤ) + 1)) = 2 * ((k : ℤ) + 1) - 1 := by
    have : (-1 : ℤ) = (2 * ((k : ℤ) + 1) - 1) + 2 * ((k : ℤ) + 1) * (-1) := by ring
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hm]
  have h1 : 2 * ((k : ℤ) + 1) - 1 ≠ (r : ℤ) := by omega
  have h2 : 2 * ((k : ℤ) + 1) - 1 ≠ 2 * ((k : ℤ) + 1) - 2 - (r : ℤ) := by omega
  simp [h1, h2]

private lemma wZ_reflect (k r : ℕ) (hr : r < k) (z : ℤ) : wZ k r (-2 - z) = -wZ k r z := by
  unfold wZ
  set M : ℤ := 2 * ((k : ℤ) + 1)
  have hM : 0 < M := by omega
  have h1 : 0 ≤ z % M ∧ z % M < M := ⟨Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z hM⟩
  have h2 : 0 ≤ (-2 - z) % M ∧ (-2 - z) % M < M :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩
  have hdvd : M ∣ ((-2 - z) % M + z % M + 2) := by
    have hq1 := Int.emod_add_mul_ediv (-2 - z) M
    have hq2 := Int.emod_add_mul_ediv z M
    refine ⟨-((-2 - z) / M + z / M), ?_⟩
    linarith
  rcases hdvd with ⟨q, hq⟩
  have hq_lo : 1 ≤ q := by nlinarith
  have hq_hi : q ≤ 2 := by nlinarith
  have hq_val : q = 1 ∨ q = 2 := by omega
  have hiff1 : (-2 - z) % M = (r : ℤ) ↔ z % M = M - 2 - (r : ℤ) := by
    constructor <;> intro h <;> rcases hq_val with rfl | rfl <;> linarith
  have hiff2 : (-2 - z) % M = M - 2 - (r : ℤ) ↔ z % M = (r : ℤ) := by
    constructor <;> intro h <;> rcases hq_val with rfl | rfl <;> linarith
  have hne : (r : ℤ) ≠ M - 2 - (r : ℤ) := by omega

  by_cases c1 : z % M = (r : ℤ)
  · have a1 : (-2 - z) % M ≠ (r : ℤ) := fun h => hne (c1.symm.trans (hiff1.1 h))
    have a2 : (-2 - z) % M = M - 2 - (r : ℤ) := hiff2.2 c1
    simp [c1, a1, a2, hne.symm]
  · by_cases c2 : z % M = M - 2 - (r : ℤ)
    · have a1 : (-2 - z) % M = (r : ℤ) := hiff1.2 c2
      simp [c1, c2, a1, hne.symm]
    · have a1 : (-2 - z) % M ≠ (r : ℤ) := fun h => c2 (hiff1.1 h)
      have a2 : (-2 - z) % M ≠ M - 2 - (r : ℤ) := fun h => c1 (hiff2.1 h)
      simp [c1, c2, a1, a2]

private lemma Uop_wZ_formula (k r : ℕ) (hr : r < k) (m : ℕ) :
    ∀ i : ℕ, Uop m (fun j => wZ k r (j : ℤ)) i =
      ∑ t ∈ Finset.range (m + 1), wZ k r ((i : ℤ) + (m : ℤ) - 2 * (t : ℤ)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i
    match m with
    | 0 => simp [Uop]
    | 1 =>
      simp only [Uop, Bop, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      by_cases hi : i = 0
      · subst hi
        have hneg := wZ_neg_one k r hr
        simp only [↓reduceIte, zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, mul_one]
        rw [show (1 : ℤ) - 2 = -1 by omega, hneg, add_zero]
      · simp only [hi, ↓reduceIte, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, mul_one]
        have hm1 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
        have hp1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
        have hsub : (i : ℤ) + 1 - 2 = (i : ℤ) - 1 := by omega
        rw [hm1, hp1, hsub, add_comm]
    | m + 2 =>
      change Bop (Uop (m + 1) (fun j => wZ k r (j : ℤ))) i - Uop m (fun j => wZ k r (j : ℤ)) i = _
      unfold Bop
      rw [ih (m + 1) (by omega) (i + 1), ih m (by omega) i]
      have h0sum : ∑ t ∈ Finset.range (m + 2), wZ k r ((m : ℤ) - 2 * (t : ℤ)) = 0 := by
        have hrev := Finset.sum_range_reflect (fun t => wZ k r ((m : ℤ) - 2 * (t : ℤ))) (m + 2)
        have hneg : ∑ t ∈ Finset.range (m + 2), wZ k r ((m : ℤ) - 2 * ((m + 2 - 1 - t : ℕ) : ℤ)) =
            - ∑ t ∈ Finset.range (m + 2), wZ k r ((m : ℤ) - 2 * (t : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mem_range] at ht
          have heq : (m : ℤ) - 2 * ((m + 2 - 1 - t : ℕ) : ℤ) = -2 - ((m : ℤ) - 2 * (t : ℤ)) := by omega
          rw [heq, wZ_reflect k r hr]
        rw [hrev] at hneg
        -- Since ℤ[X] has char 0: S = -S -> S = 0
        have h2 : (2 : ℤ[X]) * ∑ t ∈ Finset.range (m + 2), wZ k r ((m : ℤ) - 2 * (t : ℤ)) = 0 := by
          linear_combination hneg
        rcases mul_eq_zero.1 h2 with h2z | hs
        · exfalso; exact (by norm_num : (2 : ℤ[X]) ≠ 0) h2z
        · exact hs
      have hprev : (if i = 0 then 0 else Uop (m + 1) (fun j => wZ k r (j : ℤ)) (i - 1)) =
          ∑ t ∈ Finset.range (m + 2), wZ k r ((i : ℤ) + (m : ℤ) - 2 * (t : ℤ)) := by
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, Nat.cast_zero, zero_add]
          exact h0sum.symm
        · simp only [hi, ↓reduceIte, ih (m + 1) (by omega) (i - 1)]
          apply Finset.sum_congr rfl
          intro t _
          congr 1; omega
      rw [hprev]
      rw [Finset.sum_range_succ (fun t => wZ k r ((i : ℤ) + (m : ℤ) - 2 * (t : ℤ))) (m + 1)]
      rw [show (∑ t ∈ Finset.range (m + 1), wZ k r ((i : ℤ) + (m : ℤ) - 2 * (t : ℤ))) +
          wZ k r ((i : ℤ) + (m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) +
          (∑ t ∈ Finset.range (m + 2), wZ k r (((i + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) - 2 * (t : ℤ))) -
          (∑ t ∈ Finset.range (m + 1), wZ k r ((i : ℤ) + (m : ℤ) - 2 * (t : ℤ))) =
          (∑ t ∈ Finset.range (m + 2), wZ k r (((i + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) - 2 * (t : ℤ))) +
          wZ k r ((i : ℤ) + (m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) by ring]
      rw [Finset.sum_range_succ (fun t => wZ k r ((i : ℤ) + ((m + 2 : ℕ) : ℤ) - 2 * (t : ℤ))) (m + 2)]
      congr 1
      · apply Finset.sum_congr rfl; intro t _; congr 1; omega
      · congr 1; omega

private lemma Uop_wZ_eq_zero (k r : ℕ) (hr : r < k) (i : ℕ) :
    Uop k (fun j => wZ k r (j : ℤ)) i = 0 := by
  rw [Uop_wZ_formula k r hr k i]
  set M : ℤ := 2 * ((k : ℤ) + 1)
  have hM : 0 < M := by omega
  have hmod2 : ∀ x : ℤ, (x % M) % 2 = x % 2 := by
    intro x
    have hq := Int.emod_add_mul_ediv x M
    have : M * (x / M) = 2 * (((k : ℤ) + 1) * (x / M)) := by simp only [M]; ring
    omega
  by_cases hpar : ((i : ℤ) + (k : ℤ) - (r : ℤ)) % 2 = 0
  · have hex_gen : ∀ (target : ℤ), 0 ≤ target → target < M → ((i : ℤ) + (k : ℤ) - target) % 2 = 0 →
        ∃ t ∈ Finset.range (k + 1), ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)) % M = target := by
      intro target ht0 htM htp
      set rem := ((i : ℤ) + (k : ℤ) - target) % M
      have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
      have hremM : rem < M := Int.emod_lt_of_pos _ hM
      have hrem2 : rem % 2 = 0 := by rw [hmod2]; exact htp
      set d := rem / 2
      have hd0 : 0 ≤ d := by omega
      have hdk : d < (k : ℤ) + 1 := by omega
      refine ⟨d.toNat, Finset.mem_range.2 (by omega), ?_⟩
      have h2d : 2 * (d.toNat : ℤ) = rem := by omega
      have hq := Int.emod_add_mul_ediv ((i : ℤ) + (k : ℤ) - target) M
      have heq : (i : ℤ) + (k : ℤ) - 2 * (d.toNat : ℤ) = target + M * (((i : ℤ) + (k : ℤ) - target) / M) := by
        linarith
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ht0 htM]
    obtain ⟨t₁, ht₁, hval₁⟩ := hex_gen (r : ℤ) (by omega) (by omega) hpar
    have hpar2 : ((i : ℤ) + (k : ℤ) - (M - 2 - (r : ℤ))) % 2 = 0 := by
      have : (i : ℤ) + (k : ℤ) - (M - 2 - (r : ℤ)) = ((i : ℤ) + (k : ℤ) - (r : ℤ)) + 2 * ((r : ℤ) - (k : ℤ)) := by
        simp only [M]; ring
      rw [this, Int.add_mul_emod_self_left]; exact hpar
    obtain ⟨t₂, ht₂, hval₂⟩ := hex_gen (M - 2 - (r : ℤ)) (by omega) (by omega) hpar2
    have hne : t₁ ≠ t₂ := by
      intro heq; subst heq; rw [hval₁] at hval₂; omega
    have hinj : ∀ a b : ℕ, a < k + 1 → b < k + 1 →
        ((i : ℤ) + (k : ℤ) - 2 * (a : ℤ)) % M = ((i : ℤ) + (k : ℤ) - 2 * (b : ℤ)) % M → a = b := by
      intro a b ha hb h
      have hq1 := Int.emod_add_mul_ediv ((i : ℤ) + (k : ℤ) - 2 * (a : ℤ)) M
      have hq2 := Int.emod_add_mul_ediv ((i : ℤ) + (k : ℤ) - 2 * (b : ℤ)) M
      have hdvd : M ∣ 2 * ((b : ℤ) - (a : ℤ)) :=
        ⟨((i : ℤ) + (k : ℤ) - 2 * (a : ℤ)) / M - ((i : ℤ) + (k : ℤ) - 2 * (b : ℤ)) / M, by linarith⟩
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    have hsum : ∑ t ∈ Finset.range (k + 1), wZ k r ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)) =
        wZ k r ((i : ℤ) + (k : ℤ) - 2 * (t₁ : ℤ)) + wZ k r ((i : ℤ) + (k : ℤ) - 2 * (t₂ : ℤ)) := by
      rw [← Finset.sum_subset (show ({t₁, t₂} : Finset ℕ) ⊆ Finset.range (k + 1) by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)]
      · rw [Finset.sum_pair hne]
      · intro t ht htn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htn
        rw [Finset.mem_range] at ht
        unfold wZ
        have h1 : ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)) % M ≠ (r : ℤ) := by
          intro h; exact htn.1 (hinj t t₁ ht (Finset.mem_range.1 ht₁) (h.trans hval₁.symm))
        have h2 : ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)) % M ≠ M - 2 - (r : ℤ) := by
          intro h; exact htn.2 (hinj t t₂ ht (Finset.mem_range.1 ht₂) (h.trans hval₂.symm))
        simp [M, h1, h2]
    rw [hsum]
    unfold wZ
    simp only [M] at hval₁ hval₂
    rw [hval₁, hval₂]
    simp only [↓reduceIte, show (2 * ((k : ℤ) + 1) - 2 - (r : ℤ)) ≠ (r : ℤ) by omega]
    ring
  · apply Finset.sum_eq_zero
    intro t _
    unfold wZ
    have h1 : ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)) % M ≠ (r : ℤ) := by
      intro h; have := hmod2 ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)); rw [h] at this; omega
    have h2 : ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)) % M ≠ M - 2 - (r : ℤ) := by
      intro h; have := hmod2 ((i : ℤ) + (k : ℤ) - 2 * (t : ℤ)); rw [h] at this; omega
    simp [M, h1, h2]

private lemma Aop_uNeg_eq_zero (i : ℕ) : Aop uNeg i = 0 := by
  unfold Aop Bop
  cases i with
  | zero => simp [uNeg_zero, uNeg_one]
  | succ i' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show i' + 1 + 1 = i' + 2 by omega, uNeg_succ_succ]
    ring

private lemma Aop_duNeg_eq_neg_uNeg (i : ℕ) :
    Aop (fun j => (uNeg j).derivative) i = -uNeg i := by
  unfold Aop Bop
  cases i with
  | zero =>
    simp [uNeg_zero, uNeg_one]
  | succ i' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec : uNeg (i' + 2) + X * uNeg (i' + 1) + uNeg i' = 0 := by
      rw [uNeg_succ_succ]; ring
    have hd := congrArg Polynomial.derivative hrec
    simp only [derivative_add, derivative_mul, derivative_X, one_mul, derivative_zero] at hd
    rw [show i' + 1 + 1 = i' + 2 by omega]
    linear_combination hd

private noncomputable def Vcol (k : ℕ) (c : Fin (k + 2)) (j : ℕ) : ℤ[X] :=
  if hc : c.val < k then wZ k c.val (j : ℤ)
  else if c.val = k then uNeg j
  else (uNeg j).derivative

private lemma op_Vcol_eq_zero (k : ℕ) (c : Fin (k + 2)) (i : ℕ) :
    Aop (Aop (Uop k (Vcol k c))) i = 0 := by
  unfold Vcol
  by_cases hc : c.val < k
  · simp only [hc, ↓reduceDIte]
    have h0 : Uop k (fun j => wZ k c.val (j : ℤ)) = fun _ => 0 :=
      funext fun j => Uop_wZ_eq_zero k c.val hc j
    have h1 : Aop (fun _ => (0 : ℤ[X])) = fun _ => 0 := funext fun j => Aop_zero j
    rw [h0, h1, Aop_zero]
  · simp only [hc, ↓reduceDIte]
    by_cases hck : c.val = k
    · simp only [hck, ↓reduceIte]
      have hA : Aop (Uop k uNeg) = Uop k (Aop uNeg) := funext fun j => Aop_Uop_comm k uNeg j
      rw [hA, Aop_Uop_comm]
      have h0 : Aop uNeg = fun _ => 0 := funext fun j => Aop_uNeg_eq_zero j
      rw [h0]
      have h1 : Aop (fun _ => (0 : ℤ[X])) = fun _ => 0 := funext fun j => Aop_zero j
      rw [h1, Uop_zero]
    · simp only [hck, ↓reduceIte]
      have hA1 : Aop (Uop k (fun j => (uNeg j).derivative)) =
          Uop k (Aop (fun j => (uNeg j).derivative)) :=
        funext fun j => Aop_Uop_comm k _ j
      rw [hA1, Aop_Uop_comm]
      have h1 : Aop (fun j => (uNeg j).derivative) = fun j => (-1 : ℤ[X]) * uNeg j := by
        funext j; rw [Aop_duNeg_eq_neg_uNeg]; ring
      rw [h1]
      have h2 : Aop (fun j => (-1 : ℤ[X]) * uNeg j) = fun _ => 0 := by
        funext j; rw [Aop_smul, Aop_uNeg_eq_zero, mul_zero]
      rw [h2, Uop_zero]

private noncomputable def Vmat (k s : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ[X] :=
  Matrix.of (fun r c => Vcol k c (s + r.val))

private lemma hankel_mul_Vmat_zero (k s : ℕ) :
    CiglerConjecture14.hankel k 2 s * (Vmat k 0).det =
      (-1 : ℤ[X]) ^ (s * (k + 2)) * (Vmat k s).det := by
  -- Use Sum types Fin s ⊕ Fin (k + 2) for clean block determinants!
  let eIdx : Fin s ⊕ Fin (k + 2) ≃ Fin (s + (k + 2)) := finSumFinEquiv
  let eIdx2 : Fin (k + 2) ⊕ Fin s ≃ Fin ((k + 2) + s) := finSumFinEquiv
  -- Define Q : Matrix (Fin s ⊕ Fin (k+2)) (Fin (s + k + 2)) and W : Matrix (Fin (s + k + 2)) (Fin s ⊕ Fin (k+2))
  -- Even cleaner: both indexed by Fin s ⊕ Fin (k + 2)!
  let valOf : Fin s ⊕ Fin (k + 2) → ℕ := Sum.elim (fun i => i.val) (fun r => s + r.val)
  let Q : Matrix (Fin s ⊕ Fin (k + 2)) (Fin s ⊕ Fin (k + 2)) ℤ[X] :=
    Matrix.of fun row col =>
      match row with
      | Sum.inl i => Gentry k i.val (valOf col)
      | Sum.inr r => if valOf col = r.val then 1 else 0
  let W : Matrix (Fin s ⊕ Fin (k + 2)) (Fin s ⊕ Fin (k + 2)) ℤ[X] :=
    Matrix.of fun row col =>
      match col with
      | Sum.inl j => if row = Sum.inl j then 1 else 0
      | Sum.inr c => Vcol k c (valOf row)
  -- 1. det(W) = det(Vmat k s) because W is block upper-triangular with blocks I_s and Vmat k s
  have hW_block : W = Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) ℤ[X])
      (Matrix.of fun i c => Vcol k c i.val)
      (0 : Matrix (Fin (k + 2)) (Fin s) ℤ[X])
      (Vmat k s) := by
    ext row col
    cases row <;> cases col <;> simp [W, Vmat, valOf, Matrix.one_apply]
  have hWdet : W.det = (Vmat k s).det := by
    rw [hW_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  -- 2. Q * W is block lower-triangular with blocks G_s and Vmat k 0!
  have hQW_block : Q * W = Matrix.fromBlocks
      (Matrix.of fun i j : Fin s => Gentry k i.val j.val)
      (0 : Matrix (Fin s) (Fin (k + 2)) ℤ[X])
      (Matrix.of fun r j => if j.val = r.val then 1 else 0)
      (Vmat k 0) := by
    apply Matrix.ext
    intro row col
    cases row with
    | inl i =>
      cases col with
      | inl j =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.of_apply, Q, W, valOf, Sum.elim_inl, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      | inr c =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, Matrix.of_apply, Q, W, valOf, Sum.elim_inl, Sum.elim_inr]
        have hsum : (∑ x : Fin s, Gentry k i.val x.val * Vcol k c x.val) +
            (∑ x : Fin (k + 2), Gentry k i.val (s + x.val) * Vcol k c (s + x.val)) =
            ∑ j ∈ Finset.range (s + (k + 2)), Gentry k i.val j * Vcol k c j := by
          rw [Finset.sum_range_add,
            Fin.sum_univ_eq_sum_range (fun x => Gentry k i.val x * Vcol k c x),
            Fin.sum_univ_eq_sum_range (fun x => Gentry k i.val (s + x) * Vcol k c (s + x))]
        have hres : Aop (Aop (Uop k (Vcol k c))) i.val = 0 := op_Vcol_eq_zero k c i.val
        rw [hsum, ← op_apply_eq_sum k i.val (s + (k + 2)) (by omega) (Vcol k c), hres]
    | inr r =>
      cases col with
      | inl j =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply, Q, W]
        have h0 : ∑ x : Fin (k + 2), (if valOf (Sum.inr x) = r.val then (1 : ℤ[X]) else 0) *
            (if (Sum.inr x : Fin s ⊕ Fin (k + 2)) = Sum.inl j then 1 else 0) = 0 := by simp
        rw [h0, add_zero, Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one]; split_ifs <;> simp [valOf] at * <;> omega
        · intro x _ hxj; simp [hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      | inr c =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Q, W, Vmat, zero_add]
        have h1 : ∑ x : Fin s, (if valOf (Sum.inl x) = r.val then (1 : ℤ[X]) else 0) * Vcol k c (valOf (Sum.inl x)) =
            ∑ x : Fin s, (if x.val = r.val then (1 : ℤ[X]) else 0) * Vcol k c x.val := by
          refine Finset.sum_congr rfl fun x _ => ?_; simp only [valOf, Sum.elim_inl]; rfl
        have h2 : ∑ x : Fin (k + 2), (if valOf (Sum.inr x) = r.val then (1 : ℤ[X]) else 0) * Vcol k c (valOf (Sum.inr x)) =
            ∑ x : Fin (k + 2), (if s + x.val = r.val then (1 : ℤ[X]) else 0) * Vcol k c (s + x.val) := by
          refine Finset.sum_congr rfl fun x _ => ?_; simp only [valOf, Sum.elim_inr]; rfl
        rw [h1, h2]
        have hsum : (∑ x : Fin s, (if x.val = r.val then (1 : ℤ[X]) else 0) * Vcol k c x.val) +
            (∑ x : Fin (k + 2), (if s + x.val = r.val then (1 : ℤ[X]) else 0) * Vcol k c (s + x.val)) =
            ∑ j ∈ Finset.range (s + (k + 2)), (if j = r.val then (1 : ℤ[X]) else 0) * Vcol k c j := by
          rw [Finset.sum_range_add,
            Fin.sum_univ_eq_sum_range (fun x => (if x = r.val then (1 : ℤ[X]) else 0) * Vcol k c x),
            Fin.sum_univ_eq_sum_range (fun x => (if s + x = r.val then (1 : ℤ[X]) else 0) * Vcol k c (s + x))]
        rw [hsum, Finset.sum_eq_single r.val]
        · simp
        · intro j _ hjr; simp [hjr]
        · intro hr; exact absurd (Finset.mem_range.2 (by omega)) hr
  have hQWdet : (Q * W).det = CiglerConjecture14.hankel k 2 s * (Vmat k 0).det := by
    rw [hQW_block, Matrix.det_fromBlocks_zero₁₂, hankel_eq_det_G]
  -- 3. det(Q) = (-1)^(s * (k + 2))!
  -- Reindex rows by swap (Fin s ⊕ Fin (k+2) -> Fin (k+2) ⊕ Fin s) and cols by valOf -> Fin (k+2) ⊕ Fin s
  let σrow : Fin s ⊕ Fin (k + 2) ≃ Fin (k + 2) ⊕ Fin s := Equiv.sumComm (Fin s) (Fin (k + 2))
  let σcol : Fin s ⊕ Fin (k + 2) ≃ Fin (k + 2) ⊕ Fin s :=
    (finSumFinEquiv.trans (finCongr (Nat.add_comm s (k + 2)))).trans finSumFinEquiv.symm
  let Q' : Matrix (Fin (k + 2) ⊕ Fin s) (Fin (k + 2) ⊕ Fin s) ℤ[X] :=
    Q.submatrix σrow.symm σcol.symm
  have hval_col : ∀ y : Fin (k + 2) ⊕ Fin s,
      valOf (σcol.symm y) = Sum.elim (fun r => r.val) (fun j => (k + 2) + j.val) y := by
    intro y
    have h1 : ∀ z : Fin s ⊕ Fin (k + 2), valOf z = (finSumFinEquiv z).val := by
      intro z; cases z <;> simp [valOf, finSumFinEquiv]
    rw [h1]
    cases y with
    | inl r => simp [σcol, Equiv.trans_apply, Equiv.symm_trans_apply, finCongr, finSumFinEquiv_apply_left]
    | inr j => simp [σcol, Equiv.trans_apply, Equiv.symm_trans_apply, finCongr, finSumFinEquiv_apply_right]; omega
  have hQ'_block : Q' = Matrix.fromBlocks
      (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ[X])
      (0 : Matrix (Fin (k + 2)) (Fin s) ℤ[X])
      (Matrix.of fun i r => Gentry k i.val r.val)
      (Matrix.of fun i j => Gentry k i.val ((k + 2) + j.val)) := by
    ext row col
    cases row with
    | inl r =>
      cases col with
      | inl c =>
        simp only [Q', Matrix.submatrix_apply, σrow, Equiv.sumComm_symm, Equiv.sumComm_apply,
          Sum.swap_inl, Q, Matrix.of_apply, hval_col, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply, Fin.ext_iff, eq_comm]
      | inr j =>
        simp only [Q', Matrix.submatrix_apply, σrow, Equiv.sumComm_symm, Equiv.sumComm_apply,
          Sum.swap_inl, Q, Matrix.of_apply, hval_col, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        have : (k + 2) + j.val ≠ r.val := by omega
        simp [this]
    | inr i =>
      cases col with
      | inl c =>
        simp only [Q', Matrix.submatrix_apply, σrow, Equiv.sumComm_symm, Equiv.sumComm_apply,
          Sum.swap_inr, Q, Matrix.of_apply, hval_col, Sum.elim_inl, Matrix.fromBlocks_apply₂₁]
      | inr j =>
        simp only [Q', Matrix.submatrix_apply, σrow, Equiv.sumComm_symm, Equiv.sumComm_apply,
          Sum.swap_inr, Q, Matrix.of_apply, hval_col, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
  have hQ'det : Q'.det = 1 := by
    rw [hQ'_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have hlt : (Matrix.of fun i j : Fin s => Gentry k i.val ((k + 2) + j.val)).BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt' : i.val < j.val := hij
      exact Aop_Aop_Uop_eVec_gt k ((k + 2) + j.val) i.val (by omega)
    rw [Matrix.det_of_isLowerTriangular _ hlt]
    apply Finset.prod_eq_one
    intro i _
    simp only [Matrix.of_apply]
    rw [show (k + 2) + i.val = i.val + k + 2 by omega]
    exact Aop_Aop_Uop_eVec_eq k i.val
  -- Relate Q.det and Q'.det via the permutation sign of σrow.symm.trans σcol
  have hQdet : Q.det = (-1 : ℤ[X]) ^ (s * (k + 2)) := by
    let π : Equiv.Perm (Fin s ⊕ Fin (k + 2)) := σrow.trans σcol.symm
    have hsub : Q.submatrix id π = Matrix.reindex σrow.symm σrow.symm Q' := by
      ext a b
      simp [Q', π, Matrix.reindex_apply]
    have h1 := congrArg Matrix.det hsub
    rw [Matrix.det_reindex_self, hQ'det, Matrix.det_permute'] at h1
    have hsign : (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (s * (k + 2)) := by
      let e := finSumFinEquiv (m := s) (n := k + 2)
      let τ : Equiv.Perm (Fin (s + (k + 2))) := (e.symm.trans π).trans e
      have hsign_eq : Equiv.Perm.sign π = Equiv.Perm.sign τ := by
        have : τ = e.permCongr π := rfl
        rw [this, Equiv.Perm.sign_permCongr]
      rw [hsign_eq]
      have hτ : ∀ x : Fin (s + (k + 2)), (τ x).val =
          if x.val < s then x.val + (k + 2) else x.val - s := by
        intro x
        simp only [τ, π, e, σcol, σrow, Equiv.trans_apply, Equiv.sumComm_apply,
          Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm]
        cases hx : finSumFinEquiv.symm x with
        | inl j =>
          have hx' : x = finSumFinEquiv (Sum.inl j) := by
            have := congrArg finSumFinEquiv hx; simpa using this
          have hxv : x.val = j.val := by rw [hx', finSumFinEquiv_apply_left]; rfl
          simp [hxv, j.isLt, finSumFinEquiv_apply_right, finCongr]
        | inr r =>
          have hx' : x = finSumFinEquiv (Sum.inr r) := by
            have := congrArg finSumFinEquiv hx; simpa using this
          have hxv : x.val = s + r.val := by rw [hx', finSumFinEquiv_apply_right]; rfl
          simp [hxv, finSumFinEquiv_apply_left, finCongr]
      have hrot : τ = (finRotate (s + (k + 2))) ^ (k + 2) := by
        ext x
        rw [hτ x]
        have hstep : ∀ z : Fin (s + (k + 2)),
            (finRotate (s + (k + 2)) z).val = (z.val + 1) % (s + (k + 2)) := by
          intro z
          haveI : NeZero (s + (k + 2)) := ⟨by omega⟩
          rw [finRotate_apply, Fin.val_add, Fin.val_one]
        have hpow : ∀ (m : ℕ) (y : Fin (s + (k + 2))),
            (((finRotate (s + (k + 2))) ^ m) y).val = (y.val + m) % (s + (k + 2)) := by
          intro m
          induction m with
          | zero => intro y; simp [Nat.mod_eq_of_lt y.isLt]
          | succ m ihm =>
            intro y
            rw [pow_succ', Equiv.Perm.mul_apply, hstep, ihm,
              show y.val + (m + 1) = (y.val + m) + 1 by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hpow (k + 2) x]
        split_ifs with hxs
        · exact (Nat.mod_eq_of_lt (by omega)).symm
        · have : x.val + (k + 2) = (x.val - s) + (s + (k + 2)) * 1 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hrot, map_pow, sign_finRotate, ← pow_mul]
      have hpar : ((s + (k + 2) - 1) * (k + 2)) % 2 = (s * (k + 2)) % 2 := by
        have h1 : (s + (k + 2) - 1) * (k + 2) = s * (k + 2) + (k + 1) * (k + 2) := by
          rw [show s + (k + 2) - 1 = s + (k + 1) by omega]; ring
        have h2 : ∃ q, (k + 1) * (k + 2) = 2 * q := by
          rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact ⟨(2 * m + 1) * (m + 1), by subst hm; ring⟩
          · exact ⟨(m + 1) * (2 * m + 3), by subst hm; ring⟩
        rcases h2 with ⟨q, hq⟩
        rw [h1, hq]; omega
      have heq_u : ((-1 : ℤˣ) ^ ((s + (k + 2) - 1) * (k + 2)) : ℤ) = (-1 : ℤ) ^ (s * (k + 2)) := by
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        rcases Nat.even_or_odd (s * (k + 2)) with he | ho
        · have he' : Even ((s + (k + 2) - 1) * (k + 2)) := by
            rw [Nat.even_iff]; rw [Nat.even_iff] at he; omega
          rw [he.neg_one_pow, he'.neg_one_pow]
        · have ho' : Odd ((s + (k + 2) - 1) * (k + 2)) := by
            rw [Nat.odd_iff]; rw [Nat.odd_iff] at ho; omega
          rw [ho.neg_one_pow, ho'.neg_one_pow]
      exact heq_u
    have h1' : ((Equiv.Perm.sign π : ℤ) : ℤ[X]) * Q.det = 1 := by
      simpa [Units.smul_def, zsmul_eq_mul] using h1
    rw [hsign] at h1'
    have hsq : ((-1 : ℤ[X]) ^ (s * (k + 2))) * ((-1 : ℤ[X]) ^ (s * (k + 2))) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcast : (((-1 : ℤ) ^ (s * (k + 2)) : ℤ) : ℤ[X]) = (-1 : ℤ[X]) ^ (s * (k + 2)) := by
      push_cast; rfl
    rw [hcast] at h1'
    calc Q.det = ((-1 : ℤ[X]) ^ (s * (k + 2))) * (((-1 : ℤ[X]) ^ (s * (k + 2))) * Q.det) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℤ[X]) ^ (s * (k + 2)) := by rw [h1', mul_one]
  rw [← hQWdet, Matrix.det_mul, hQdet, hWdet]

-- Evaluate det(Vmat k ((k + 1) * n))!
private lemma wZ_shift_mul (k r n j : ℕ) (hr : r < k) (hj : j < k) :
    wZ k r (((k + 1) * n + j : ℕ) : ℤ) =
      if j = (if n % 2 = 0 then r else k - 1 - r) then (-1 : ℤ[X]) ^ n else 0 := by
  unfold wZ
  set M : ℤ := 2 * (k + 1)
  have hdiv : (((k + 1) * n + j : ℕ) : ℤ) % M =
      if n % 2 = 0 then (j : ℤ) else (k + 1 : ℤ) + (j : ℤ) := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h0 : n % 2 = 0 := by omega
      simp only [h0, ↓reduceIte]
      have : (((k + 1) * n + j : ℕ) : ℤ) = (j : ℤ) + M * (m : ℤ) := by
        simp only [M, hm]; push_cast; ring
      rw [this, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h1 : n % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceIte]
      have : (((k + 1) * n + j : ℕ) : ℤ) = ((k + 1 : ℤ) + (j : ℤ)) + M * (m : ℤ) := by
        simp only [M, hm]; push_cast; ring
      rw [this, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hdiv]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : n % 2 = 0 := by omega
    have hpow : (-1 : ℤ[X]) ^ n = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
    simp only [h0, ↓reduceIte, hpow]
    by_cases hjr : j = r
    · subst hjr; simp
    · have hne1 : (j : ℤ) ≠ (r : ℤ) := by omega
      have hne2 : (j : ℤ) ≠ M - 2 - (r : ℤ) := by omega
      rw [if_neg hne1, if_neg hne2, if_neg hjr]
  · have h1 : n % 2 ≠ 0 := by omega
    have hpow : (-1 : ℤ[X]) ^ n = -1 := by rw [hm, pow_add, pow_mul]; norm_num
    simp only [h1, ↓reduceIte, hpow]
    by_cases hjr : j = k - 1 - r
    · subst hjr
      have heq1 : (k : ℤ) + 1 + ((k - 1 - r : ℕ) : ℤ) = M - 2 - (r : ℤ) := by omega
      have hne1 : (k : ℤ) + 1 + ((k - 1 - r : ℕ) : ℤ) ≠ (r : ℤ) := by omega
      rw [if_neg hne1, if_pos heq1, if_pos rfl]
    · have hne1 : (k : ℤ) + 1 + (j : ℤ) ≠ (r : ℤ) := by omega
      have hne2 : (k : ℤ) + 1 + (j : ℤ) ≠ M - 2 - (r : ℤ) := by omega
      rw [if_neg hne1, if_neg hne2, if_neg hjr]

private lemma wZ_shift_k (k r n : ℕ) (hr : r < k) :
    wZ k r (((k + 1) * n + k : ℕ) : ℤ) = 0 := by
  unfold wZ
  set M : ℤ := 2 * ((k : ℤ) + 1)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : (((k + 1) * n + k : ℕ) : ℤ) % M = (k : ℤ) := by
      have : (((k + 1) * n + k : ℕ) : ℤ) = (k : ℤ) + M * (m : ℤ) := by
        simp only [M, hm]; push_cast; ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    have h1 : (k : ℤ) ≠ (r : ℤ) := by omega
    have h2 : (k : ℤ) ≠ M - 2 - (r : ℤ) := by omega
    simp [h1, h2]
  · have hmod : (((k + 1) * n + k : ℕ) : ℤ) % M = 2 * (k : ℤ) + 1 := by
      have : (((k + 1) * n + k : ℕ) : ℤ) = (2 * (k : ℤ) + 1) + M * (m : ℤ) := by
        simp only [M, hm]; push_cast; ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    have h1 : 2 * (k : ℤ) + 1 ≠ (r : ℤ) := by omega
    have h2 : 2 * (k : ℤ) + 1 ≠ M - 2 - (r : ℤ) := by omega
    simp [h1, h2]

private lemma det_Vmat_mul (k n : ℕ) (hk : 0 < k) :
    (Vmat k ((k + 1) * n)).det =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n) * (-(uNeg ((k + 1) * n + k)) ^ 2) := by
  -- Add row (k - 1) to row (k + 1) in Vmat k ((k + 1) * n)!
  let rowKm1 : Fin (k + 2) := ⟨k - 1, by omega⟩
  let rowKp1 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hne : rowKp1 ≠ rowKm1 := by simp [rowKp1, rowKm1, Fin.ext_iff]; omega
  let M' := (Vmat k ((k + 1) * n)).updateRow rowKp1
    (Vmat k ((k + 1) * n) rowKp1 + Vmat k ((k + 1) * n) rowKm1)
  have hdet_eq : M'.det = (Vmat k ((k + 1) * n)).det := by
    have := Matrix.det_updateRow_add_smul_self (Vmat k ((k + 1) * n)) hne (1 : ℤ[X])
    simpa [M'] using this
  rw [← hdet_eq]
  -- Reindex M' to Fin k ⊕ Fin 2 via finSumFinEquiv!
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  have hre : M'.det = (M'.submatrix e e).det := (Matrix.det_reindex_self e.symm M').symm
  rw [hre]
  -- Show M'.submatrix e e is block upper-triangular (bottom-left 2 × k block is 0!)
  have hbl0 : ∀ (i : Fin 2) (c : Fin k), (M'.submatrix e e) (Sum.inr i) (Sum.inl c) = 0 := by
    intro i c
    simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, M']
    fin_cases i
    · have hne_row : (Fin.natAdd k (0 : Fin 2)) ≠ rowKp1 := by simp [rowKp1, Fin.ext_iff]
      change M' (Fin.natAdd k (0 : Fin 2)) (Fin.castAdd 2 c) = 0
      simp only [M', Matrix.updateRow_ne hne_row, Vmat, Matrix.of_apply, Vcol, Fin.val_castAdd,
        c.isLt, ↓reduceDIte, Fin.val_natAdd, Fin.val_zero, add_zero]
      exact wZ_shift_k k c.val n c.isLt
    · have heq_row : (Fin.natAdd k (1 : Fin 2)) = rowKp1 := by simp [rowKp1, Fin.ext_iff]
      change M' (Fin.natAdd k (1 : Fin 2)) (Fin.castAdd 2 c) = 0
      rw [heq_row]
      simp only [M', Matrix.updateRow_self, Pi.add_apply, Vmat, Matrix.of_apply, Vcol,
        Fin.val_castAdd, c.isLt, ↓reduceDIte, rowKp1, rowKm1]
      have h1 : (k + 1) * n + (k + 1) = (k + 1) * (n + 1) + 0 := by ring
      rw [h1, wZ_shift_mul k c.val (n + 1) 0 c.isLt hk,
          wZ_shift_mul k c.val n (k - 1) c.isLt (by omega)]
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h0 : n % 2 = 0 := by omega
        have h1' : (n + 1) % 2 ≠ 0 := by omega
        simp only [h0, h1', ↓reduceIte]
        by_cases hck : c.val = k - 1
        · have hz : k - 1 - c.val = 0 := by omega
          simp [hck, hz, pow_succ]
        · have hnz : 0 ≠ k - 1 - c.val := by omega
          have hnk : k - 1 ≠ c.val := by omega
          simp [hnz, hnk]
      · have h0 : (n + 1) % 2 = 0 := by omega
        have h1' : n % 2 ≠ 0 := by omega
        simp only [h0, h1', ↓reduceIte]
        by_cases hc0 : c.val = 0
        · have hk1 : k - 1 - c.val = k - 1 := by omega
          simp [hc0, hk1, pow_succ]
        · have hnz : 0 ≠ c.val := by omega
          have hnk : k - 1 ≠ k - 1 - c.val := by omega
          simp [hnz, hnk]
  -- Write M'.submatrix e e as fromBlocks
  have hblk : M'.submatrix e e = Matrix.fromBlocks
      (Matrix.of fun (r : Fin k) (c : Fin k) => (M'.submatrix e e) (Sum.inl r) (Sum.inl c))
      (Matrix.of fun (r : Fin k) (c : Fin 2) => (M'.submatrix e e) (Sum.inl r) (Sum.inr c))
      0
      (Matrix.of fun (r : Fin 2) (c : Fin 2) => (M'.submatrix e e) (Sum.inr r) (Sum.inr c)) := by
    apply Matrix.ext
    intro r c
    cases r with
    | inl r => cases c <;> simp
    | inr r => cases c with
      | inl c => exact hbl0 r c
      | inr c => simp
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  -- Top-left k × k block det = (-1)^((k+1).choose 2 * n)
  have hTL : (Matrix.of fun r c : Fin k => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)).det =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n) := by
    have hent : ∀ r c : Fin k,
        (M'.submatrix e e) (Sum.inl r) (Sum.inl c) =
          if r.val = (if n % 2 = 0 then c.val else k - 1 - c.val) then (-1 : ℤ[X]) ^ n else 0 := by
      intro r c
      have hne_row : Fin.castAdd 2 r ≠ rowKp1 := by
        simp [rowKp1, Fin.ext_iff]; omega
      simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_left, M',
        Matrix.updateRow_ne hne_row, Vmat, Matrix.of_apply, Vcol, c.isLt, ↓reduceDIte, Fin.val_castAdd]
      exact wZ_shift_mul k c.val n r.val c.isLt r.isLt
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h0 : n % 2 = 0 := by omega
      have hpow1 : (-1 : ℤ[X]) ^ n = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      have hpow2 : (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n) = 1 := by
        rw [hm, ← two_mul, ← mul_assoc, mul_comm _ 2, mul_assoc, pow_mul]; norm_num
      have hI : Matrix.of (fun r c : Fin k => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)) = 1 := by
        apply Matrix.ext; intro r c; rw [Matrix.of_apply, hent r c]
        by_cases hrc : r = c
        · subst hrc; simp [h0, hpow1, Matrix.one_apply]
        · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
          simp [h0, hpow1, hrc, hne, Matrix.one_apply]
      rw [hI, Matrix.det_one, hpow2]
    · have h1 : n % 2 ≠ 0 := by omega
      have hpow1 : (-1 : ℤ[X]) ^ n = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      -- Matrix is (-1) • (1.submatrix Fin.rev id), det = (-1)^k * sign(Fin.rev)!
      let revPerm : Equiv.Perm (Fin k) := Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
      have hmat : Matrix.of (fun r c : Fin k => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)) =
          (-1 : ℤ[X]) • ((1 : Matrix (Fin k) (Fin k) ℤ[X]).submatrix revPerm id) := by
        ext r c
        rw [Matrix.of_apply, hent r c]
        simp only [h1, ↓reduceIte, hpow1, Matrix.smul_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply, smul_eq_mul, revPerm, Equiv.ofBijective_apply, Fin.ext_iff, Fin.val_rev]
        have hiff : r.val = k - 1 - c.val ↔ k - (r.val + 1) = c.val := by omega
        have hrl := r.isLt
        have hcl := c.isLt
        have hrevval : (revPerm r).val = k - (r.val + 1) := by
          change (Fin.rev r).val = k - (r.val + 1)
          exact Fin.val_rev r
        by_cases hrc : r.val = k - 1 - c.val
        · have h2 : revPerm r = c := Fin.ext (by omega)
          rw [if_pos hrc, if_pos (congrArg Fin.val h2)]; ring
        · have h2 : revPerm r ≠ c := by
            intro heq; have := congrArg Fin.val heq; omega
          have h2' : (revPerm r).val ≠ c.val := fun h => h2 (Fin.ext h)
          rw [if_neg hrc, if_neg h2']; ring
      rw [hmat, Matrix.det_smul, Matrix.det_permute, Matrix.det_one, mul_one, Fintype.card_fin]
      -- sign(revPerm) = (-1)^(k.choose 2), and k + k.choose 2 = (k + 1).choose 2!
      have hsign_rev : (Equiv.Perm.sign revPerm : ℤ) = (-1 : ℤ) ^ (k.choose 2) := by
        have hgen : ∀ m : ℕ,
            Equiv.Perm.sign (Equiv.ofBijective (Fin.rev : Fin m → Fin m)
              ⟨Fin.rev_injective, Fin.rev_surjective⟩) = (-1 : ℤˣ) ^ (m.choose 2) := by
          intro m
          induction m with
          | zero => simp [Subsingleton.elim _ (1 : Equiv.Perm (Fin 0))]
          | succ m ihm =>
            let revM : Equiv.Perm (Fin m) :=
              Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
            let revS : Equiv.Perm (Fin (m + 1)) :=
              Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
            let liftM : Equiv.Perm (Fin (m + 1)) :=
              Equiv.Perm.viaFintypeEmbedding revM (Fin.castSuccEmb)
            have hcomp : revS = finRotate (m + 1) * liftM := by
              apply Equiv.ext
              intro x
              apply Fin.ext
              rw [Equiv.Perm.mul_apply]
              refine Fin.lastCases ?_ ?_ x
              · have hnot : Fin.last m ∉ Set.range Fin.castSuccEmb := by
                  rintro ⟨j, hj⟩
                  exact Fin.castSucc_ne_last j hj
                have h1 : liftM (Fin.last m) = Fin.last m :=
                  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range revM Fin.castSuccEmb hnot
                rw [h1, finRotate_last]
                change (Fin.rev (Fin.last m)).val = (0 : Fin (m + 1)).val
                simp only [Fin.val_rev, Fin.val_last, Fin.val_zero, Nat.sub_self]
              · intro j
                have h1 : liftM j.castSucc = (revM j).castSucc :=
                  Equiv.Perm.viaFintypeEmbedding_apply_image revM Fin.castSuccEmb j
                rw [h1]
                have hne : (revM j).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
                rw [coe_finRotate_of_ne_last hne]
                change (Fin.rev j.castSucc).val = (Fin.rev j).castSucc.val + 1
                have hjl := j.isLt
                simp only [Fin.val_rev, Fin.val_castSucc]
                omega
            change Equiv.Perm.sign revS = (-1 : ℤˣ) ^ ((m + 1).choose 2)
            rw [hcomp, map_mul, sign_finRotate,
              Equiv.Perm.viaFintypeEmbedding_sign, ihm, ← pow_add]
            congr 1
            simp only [Nat.add_sub_cancel]
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
        have := hgen k
        rw [this]; simp
      have hcast : ((Equiv.Perm.sign revPerm : ℤ) : ℤ[X]) = (-1 : ℤ[X]) ^ (k.choose 2) := by
        rw [hsign_rev]; push_cast; rfl
      have hsm : ((Equiv.Perm.sign revPerm : ℤ) : ℤ[X]) = (-1 : ℤ[X]) ^ (k.choose 2) := hcast
      rw [hsm, ← pow_add]
      have hchoose : k + k.choose 2 = (k + 1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [hchoose, hm, mul_add, mul_one, pow_add, ← mul_assoc, mul_comm _ 2, mul_assoc, pow_mul]
      norm_num
  -- Bottom-right 2 × 2 block det = -(uNeg ((k+1)*n + k))^2!
  have hBR : (Matrix.of fun r c : Fin 2 => (M'.submatrix e e) (Sum.inr r) (Sum.inr c)).det =
      -(uNeg ((k + 1) * n + k)) ^ 2 := by
    rw [Matrix.det_fin_two]
    have hne0 : (Fin.natAdd k (0 : Fin 2)) ≠ rowKp1 := by simp [rowKp1, Fin.ext_iff]
    have heq1 : (Fin.natAdd k (1 : Fin 2)) = rowKp1 := by simp [rowKp1, Fin.ext_iff]
    have h00 : (M'.submatrix e e) (Sum.inr 0) (Sum.inr 0) = uNeg ((k + 1) * n + k) := by
      simp [M', e, hne0, Vmat, Vcol]
    have h01 : (M'.submatrix e e) (Sum.inr 0) (Sum.inr 1) = (uNeg ((k + 1) * n + k)).derivative := by
      simp [M', e, hne0, Vmat, Vcol]
    have h10 : (M'.submatrix e e) (Sum.inr 1) (Sum.inr 0) =
        uNeg ((k + 1) * n + (k + 1)) + uNeg ((k + 1) * n + (k - 1)) := by
      simp [M', e, heq1, Vmat, Vcol, rowKp1, rowKm1]
    have h11 : (M'.submatrix e e) (Sum.inr 1) (Sum.inr 1) =
        (uNeg ((k + 1) * n + (k + 1))).derivative + (uNeg ((k + 1) * n + (k - 1))).derivative := by
      simp [M', e, heq1, Vmat, Vcol, rowKp1, rowKm1]
    simp only [Matrix.of_apply, h00, h01, h10, h11]
    have hrec : uNeg ((k + 1) * n + (k + 1)) + uNeg ((k + 1) * n + (k - 1)) =
        -X * uNeg ((k + 1) * n + k) := by
      have hm : (k + 1) * n + (k + 1) = ((k + 1) * n + (k - 1)) + 2 := by omega
      have hm1 : (k + 1) * n + k = ((k + 1) * n + (k - 1)) + 1 := by omega
      rw [hm, uNeg_succ_succ, ← hm1]; ring
    have hdrec : (uNeg ((k + 1) * n + (k + 1))).derivative + (uNeg ((k + 1) * n + (k - 1))).derivative =
        -uNeg ((k + 1) * n + k) - X * (uNeg ((k + 1) * n + k)).derivative := by
      have := congrArg Polynomial.derivative hrec
      simp only [derivative_add, derivative_mul, derivative_neg, derivative_X] at this
      linear_combination this
    rw [hrec, hdrec]
    ring
  rw [hTL, hBR]


private lemma weightedSquares_eq_wronskian (k n : ℕ) :
    CiglerConjecture14.weightedSquares k n = CiglerConjecture14.wronskian k n := by
  induction n with
  | zero =>
    simp [CiglerConjecture14.weightedSquares, CiglerConjecture14.wronskian,
      CiglerConjecture14.fib, Matrix.det_fin_two_of]
  | succ n ih =>
    have hws : CiglerConjecture14.weightedSquares k (n + 1) =
        CiglerConjecture14.weightedSquares k n +
          (CiglerConjecture14.lucas (k + 1)).derivative * CiglerConjecture14.fib k (n + 1) ^ 2 := by
      simp only [CiglerConjecture14.weightedSquares, Finset.sum_range_succ]
      ring
    have hwr : CiglerConjecture14.wronskian k (n + 1) =
        CiglerConjecture14.wronskian k n +
          (CiglerConjecture14.lucas (k + 1)).derivative * CiglerConjecture14.fib k (n + 1) ^ 2 := by
      simp only [CiglerConjecture14.wronskian, Matrix.det_fin_two_of]
      have hfib : CiglerConjecture14.fib k (n + 2) =
          CiglerConjecture14.lucas (k + 1) * CiglerConjecture14.fib k (n + 1) -
            CiglerConjecture14.fib k n := rfl
      have hdfib : (CiglerConjecture14.fib k (n + 2)).derivative =
          (CiglerConjecture14.lucas (k + 1)).derivative * CiglerConjecture14.fib k (n + 1) +
            CiglerConjecture14.lucas (k + 1) * (CiglerConjecture14.fib k (n + 1)).derivative -
            (CiglerConjecture14.fib k n).derivative := by
        rw [hfib, derivative_sub, derivative_mul]
      rw [hdfib, hfib]
      ring
    rw [hws, hwr, ih]

private lemma det_Vmat_mul_add_k (k n : ℕ) (hk : 0 < k) :
    (Vmat k ((k + 1) * n + k)).det =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) * (-(uNeg k) ^ 2) *
        CiglerConjecture14.wronskian k n := by
  let s := (k + 1) * n + k
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  -- Permute rows by π = lift of finRotate (k + 1) to Fin (k + 2):
  -- sends j (< k) -> j + 1, k -> 0, k + 1 -> k + 1!
  let π : Equiv.Perm (Fin (k + 2)) :=
    Equiv.Perm.viaFintypeEmbedding (finRotate (k + 1)) Fin.castSuccEmb
  let M' : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ[X] := (Vmat k s).submatrix π id
  have hdet_M' : M'.det = (-1 : ℤ[X]) ^ k * (Vmat k s).det := by
    rw [Matrix.det_permute, Equiv.Perm.viaFintypeEmbedding_sign, sign_finRotate]
    simp only [Nat.add_sub_cancel, Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    push_cast
    rfl
  have hπ_lt : ∀ j : Fin k, (π (Fin.castAdd 2 j)).val = j.val + 1 := by
    intro j
    have hcast : Fin.castAdd 2 j = Fin.castSuccEmb (Fin.castAdd 1 j) := by
      ext; simp
    rw [hcast, Equiv.Perm.viaFintypeEmbedding_apply_image]
    have hne : Fin.castAdd 1 j ≠ Fin.last k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc]
    rw [coe_finRotate_of_ne_last hne]
    simp
  have hπ_k : (π (Fin.natAdd k (0 : Fin 2))).val = 0 := by
    have hcast : Fin.natAdd k (0 : Fin 2) = Fin.castSuccEmb (Fin.last k) := by
      ext; simp
    rw [hcast, Equiv.Perm.viaFintypeEmbedding_apply_image]
    simp [finRotate_last]
  have hπ_kp1 : (π (Fin.natAdd k (1 : Fin 2))).val = k + 1 := by
    have hnot : Fin.natAdd k (1 : Fin 2) ∉ Set.range Fin.castSuccEmb := by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this; omega
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot]
    simp
  -- Bottom-left 2 × k block of M'.submatrix e e is 0!
  have hbl0 : ∀ (r : Fin 2) (c : Fin k), (M'.submatrix e e) (Sum.inr r) (Sum.inl c) = 0 := by
    intro r c
    fin_cases r
    · change Vmat k s (π (Fin.natAdd k (0 : Fin 2))) (Fin.castAdd 2 c) = 0
      simp only [Vmat, Matrix.of_apply, Vcol, Fin.val_castAdd, c.isLt, ↓reduceDIte, hπ_k, add_zero]
      exact wZ_shift_k k c.val n c.isLt
    · change Vmat k s (π (Fin.natAdd k (1 : Fin 2))) (Fin.castAdd 2 c) = 0
      simp only [Vmat, Matrix.of_apply, Vcol, Fin.val_castAdd, c.isLt, ↓reduceDIte, hπ_kp1]
      have hidx : s + (k + 1) = (k + 1) * (n + 1) + k := by simp only [s]; ring
      rw [hidx]
      exact wZ_shift_k k c.val (n + 1) c.isLt
  have hblk : M'.submatrix e e = Matrix.fromBlocks
      (Matrix.of fun (r : Fin k) (c : Fin k) => (M'.submatrix e e) (Sum.inl r) (Sum.inl c))
      (Matrix.of fun (r : Fin k) (c : Fin 2) => (M'.submatrix e e) (Sum.inl r) (Sum.inr c))
      0
      (Matrix.of fun (r : Fin 2) (c : Fin 2) => (M'.submatrix e e) (Sum.inr r) (Sum.inr c)) := by
    apply Matrix.ext
    intro r c
    cases r with
    | inl r => cases c <;> simp
    | inr r => cases c with
      | inl c => exact hbl0 r c
      | inr c => simp
  have hM'det_prod : M'.det =
      (Matrix.of fun (r : Fin k) (c : Fin k) => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)).det *
      (Matrix.of fun (r : Fin 2) (c : Fin 2) => (M'.submatrix e e) (Sum.inr r) (Sum.inr c)).det := by
    have hre : M'.det = (M'.submatrix e e).det := by
      simpa [Matrix.reindex_apply] using (Matrix.det_reindex_self e.symm M').symm
    exact hre.trans ((congrArg Matrix.det hblk).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _))
  -- Top-left k × k block det = (-1)^((k+1).choose 2 * (n + 1))
  have hTL : (Matrix.of fun (r : Fin k) (c : Fin k) => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)).det =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) := by
    have hent : ∀ r c : Fin k,
        (M'.submatrix e e) (Sum.inl r) (Sum.inl c) =
          if r.val = (if (n + 1) % 2 = 0 then c.val else k - 1 - c.val) then
            (-1 : ℤ[X]) ^ (n + 1) else 0 := by
      intro r c
      change Vmat k s (π (Fin.castAdd 2 r)) (Fin.castAdd 2 c) = _
      simp only [Vmat, Matrix.of_apply, Vcol, Fin.val_castAdd, c.isLt, ↓reduceDIte, hπ_lt r]
      have hidx : s + (r.val + 1) = (k + 1) * (n + 1) + r.val := by simp only [s]; ring
      rw [hidx]
      exact wZ_shift_mul k c.val (n + 1) r.val c.isLt r.isLt
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h0 : (n + 1) % 2 = 0 := by omega
      have hpow1 : (-1 : ℤ[X]) ^ (n + 1) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      have hpow2 : (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) = 1 := by
        rw [hm, ← two_mul, ← mul_assoc, mul_comm _ 2, mul_assoc, pow_mul]; norm_num
      have hI : Matrix.of (fun r c : Fin k => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)) = 1 := by
        ext r c; rw [Matrix.of_apply, hent r c]; simp [h0, hpow1, Matrix.one_apply, Fin.ext_iff]
      rw [hI, Matrix.det_one, hpow2]
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have hpow1 : (-1 : ℤ[X]) ^ (n + 1) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      let revPerm : Equiv.Perm (Fin k) := Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
      have hmat : Matrix.of (fun r c : Fin k => (M'.submatrix e e) (Sum.inl r) (Sum.inl c)) =
          (-1 : ℤ[X]) • ((1 : Matrix (Fin k) (Fin k) ℤ[X]).submatrix revPerm id) := by
        apply Matrix.ext; intro r c
        rw [Matrix.of_apply, hent r c]
        simp only [h1, ↓reduceIte, hpow1, Matrix.smul_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
        have hrl := r.isLt
        have hcl := c.isLt
        have hrevval : (revPerm r).val = k - (r.val + 1) := by
          change (Fin.rev r).val = k - (r.val + 1)
          exact Fin.val_rev r
        by_cases hrc : r.val = k - 1 - c.val
        · have h2 : revPerm r = c := Fin.ext (by omega)
          rw [if_pos hrc, if_pos (congrArg Fin.val h2)]; ring
        · have h2 : revPerm r ≠ c := by
            intro heq; have := congrArg Fin.val heq; omega
          have h2' : (revPerm r).val ≠ c.val := fun h => h2 (Fin.ext h)
          rw [if_neg hrc, if_neg h2']; ring
      rw [hmat, Matrix.det_smul, Matrix.det_permute, Matrix.det_one, mul_one, Fintype.card_fin]
      have hsign_rev : (Equiv.Perm.sign revPerm : ℤ) = (-1 : ℤ) ^ (k.choose 2) := by
        have hgen : ∀ m : ℕ,
            Equiv.Perm.sign (Equiv.ofBijective (Fin.rev : Fin m → Fin m)
              ⟨Fin.rev_injective, Fin.rev_surjective⟩) = (-1 : ℤˣ) ^ (m.choose 2) := by
          intro m
          induction m with
          | zero => simp [Subsingleton.elim _ (1 : Equiv.Perm (Fin 0))]
          | succ m ihm =>
            let revM : Equiv.Perm (Fin m) :=
              Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
            let revS : Equiv.Perm (Fin (m + 1)) :=
              Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
            let liftM : Equiv.Perm (Fin (m + 1)) :=
              Equiv.Perm.viaFintypeEmbedding revM (Fin.castSuccEmb)
            have hcomp : revS = finRotate (m + 1) * liftM := by
              apply Equiv.ext
              intro x
              apply Fin.ext
              rw [Equiv.Perm.mul_apply]
              refine Fin.lastCases ?_ ?_ x
              · have hnot : Fin.last m ∉ Set.range Fin.castSuccEmb := by
                  rintro ⟨j, hj⟩
                  exact Fin.castSucc_ne_last j hj
                have h1 : liftM (Fin.last m) = Fin.last m :=
                  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range revM Fin.castSuccEmb hnot
                rw [h1, finRotate_last]
                change (Fin.rev (Fin.last m)).val = (0 : Fin (m + 1)).val
                simp only [Fin.val_rev, Fin.val_last, Fin.val_zero, Nat.sub_self]
              · intro j
                have h1 : liftM j.castSucc = (revM j).castSucc :=
                  Equiv.Perm.viaFintypeEmbedding_apply_image revM Fin.castSuccEmb j
                rw [h1]
                have hne : (revM j).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
                rw [coe_finRotate_of_ne_last hne]
                change (Fin.rev j.castSucc).val = (Fin.rev j).castSucc.val + 1
                have hjl := j.isLt
                simp only [Fin.val_rev, Fin.val_castSucc]
                omega
            change Equiv.Perm.sign revS = (-1 : ℤˣ) ^ ((m + 1).choose 2)
            rw [hcomp, map_mul, sign_finRotate,
              Equiv.Perm.viaFintypeEmbedding_sign, ihm, ← pow_add]
            congr 1
            simp only [Nat.add_sub_cancel]
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
        have := hgen k
        rw [this]; simp
      have hsm : ((Equiv.Perm.sign revPerm : ℤ) : ℤ[X]) = (-1 : ℤ[X]) ^ (k.choose 2) := by
        rw [hsign_rev]; push_cast; rfl
      rw [hsm, ← pow_add]
      have hchoose : k + k.choose 2 = (k + 1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [hchoose, hm, mul_add, mul_one, pow_add, ← mul_assoc, mul_comm _ 2, mul_assoc, pow_mul]
      norm_num
  -- Bottom-right 2 × 2 block det = (-1)^(k + 1) * (uNeg k)^2 * wronskian k n!
  have hBR : (Matrix.of fun (r : Fin 2) (c : Fin 2) => (M'.submatrix e e) (Sum.inr r) (Sum.inr c)).det =
      (-1 : ℤ[X]) ^ (k + 1) * (uNeg k) ^ 2 * CiglerConjecture14.wronskian k n := by
    rw [Matrix.det_fin_two]
    have h00 : (M'.submatrix e e) (Sum.inr 0) (Sum.inr 0) = uNeg ((k + 1) * n + k) := by
      change Vmat k s (π (Fin.natAdd k (0 : Fin 2))) (Fin.natAdd k (0 : Fin 2)) = _
      simp [Vmat, Vcol, hπ_k, s]
    have h01 : (M'.submatrix e e) (Sum.inr 0) (Sum.inr 1) = (uNeg ((k + 1) * n + k)).derivative := by
      change Vmat k s (π (Fin.natAdd k (0 : Fin 2))) (Fin.natAdd k (1 : Fin 2)) = _
      simp [Vmat, Vcol, hπ_k, s]
    have h10 : (M'.submatrix e e) (Sum.inr 1) (Sum.inr 0) = uNeg ((k + 1) * (n + 1) + k) := by
      change Vmat k s (π (Fin.natAdd k (1 : Fin 2))) (Fin.natAdd k (0 : Fin 2)) = _
      have hidx : s + (k + 1) = (k + 1) * (n + 1) + k := by simp only [s]; ring
      simp [Vmat, Vcol, hπ_kp1, hidx]
    have h11 : (M'.submatrix e e) (Sum.inr 1) (Sum.inr 1) = (uNeg ((k + 1) * (n + 1) + k)).derivative := by
      change Vmat k s (π (Fin.natAdd k (1 : Fin 2))) (Fin.natAdd k (1 : Fin 2)) = _
      have hidx : s + (k + 1) = (k + 1) * (n + 1) + k := by simp only [s]; ring
      simp [Vmat, Vcol, hπ_kp1, hidx]
    simp only [Matrix.of_apply, h00, h01, h10, h11, uNeg_shift_eq_fib,
      CiglerConjecture14.wronskian, Matrix.det_fin_two_of]
    have hd1 : ((-1 : ℤ[X]) ^ ((k + 1) * n) * uNeg k * CiglerConjecture14.fib k n).derivative =
        (-1 : ℤ[X]) ^ ((k + 1) * n) *
          ((uNeg k).derivative * CiglerConjecture14.fib k n +
            uNeg k * (CiglerConjecture14.fib k n).derivative) := by
      rw [mul_assoc, derivative_mul, derivative_pow, derivative_neg, derivative_one, neg_zero,
        mul_zero, zero_mul, zero_add, derivative_mul]
    have hd2 : ((-1 : ℤ[X]) ^ ((k + 1) * (n + 1)) * uNeg k * CiglerConjecture14.fib k (n + 1)).derivative =
        (-1 : ℤ[X]) ^ ((k + 1) * (n + 1)) *
          ((uNeg k).derivative * CiglerConjecture14.fib k (n + 1) +
            uNeg k * (CiglerConjecture14.fib k (n + 1)).derivative) := by
      rw [mul_assoc, derivative_mul, derivative_pow, derivative_neg, derivative_one, neg_zero,
        mul_zero, zero_mul, zero_add, derivative_mul]
    rw [hd1, hd2]
    have hsign : (-1 : ℤ[X]) ^ ((k + 1) * n) * (-1 : ℤ[X]) ^ ((k + 1) * (n + 1)) =
        (-1 : ℤ[X]) ^ (k + 1) := by
      rw [← pow_add, show (k + 1) * n + (k + 1) * (n + 1) = 2 * ((k + 1) * n) + (k + 1) by ring,
        pow_add, pow_mul]
      norm_num
    calc ((-1 : ℤ[X]) ^ ((k + 1) * n) * uNeg k * CiglerConjecture14.fib k n) *
            ((-1 : ℤ[X]) ^ ((k + 1) * (n + 1)) *
              ((uNeg k).derivative * CiglerConjecture14.fib k (n + 1) +
                uNeg k * (CiglerConjecture14.fib k (n + 1)).derivative)) -
          ((-1 : ℤ[X]) ^ ((k + 1) * n) *
              ((uNeg k).derivative * CiglerConjecture14.fib k n +
                uNeg k * (CiglerConjecture14.fib k n).derivative)) *
            ((-1 : ℤ[X]) ^ ((k + 1) * (n + 1)) * uNeg k * CiglerConjecture14.fib k (n + 1))
        = ((-1 : ℤ[X]) ^ ((k + 1) * n) * (-1 : ℤ[X]) ^ ((k + 1) * (n + 1))) * uNeg k ^ 2 *
            (CiglerConjecture14.fib k n * (CiglerConjecture14.fib k (n + 1)).derivative -
              (CiglerConjecture14.fib k n).derivative * CiglerConjecture14.fib k (n + 1)) := by ring
      _ = (-1 : ℤ[X]) ^ (k + 1) * uNeg k ^ 2 *
            (CiglerConjecture14.fib k n * (CiglerConjecture14.fib k (n + 1)).derivative -
              (CiglerConjecture14.fib k n).derivative * CiglerConjecture14.fib k (n + 1)) := by rw [hsign]
  -- Combine: (-1)^k * (Vmat k s).det = hTL * hBR, multiply both sides by (-1)^k!
  have hcomb : (-1 : ℤ[X]) ^ k * (Vmat k s).det =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) *
        ((-1 : ℤ[X]) ^ (k + 1) * uNeg k ^ 2 * CiglerConjecture14.wronskian k n) := by
    rw [← hdet_M', hM'det_prod, hTL, hBR]
  have hk2 : (-1 : ℤ[X]) ^ k * (-1 : ℤ[X]) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hkk1 : (-1 : ℤ[X]) ^ k * (-1 : ℤ[X]) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, hk2]; ring
  calc (Vmat k s).det
      = (-1 : ℤ[X]) ^ k * ((-1 : ℤ[X]) ^ k * (Vmat k s).det) := by rw [← mul_assoc, hk2, one_mul]
    _ = (-1 : ℤ[X]) ^ k * ((-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) *
          ((-1 : ℤ[X]) ^ (k + 1) * uNeg k ^ 2 * CiglerConjecture14.wronskian k n)) := by rw [hcomb]
    _ = (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) *
          (((-1 : ℤ[X]) ^ k * (-1 : ℤ[X]) ^ (k + 1)) * uNeg k ^ 2) * CiglerConjecture14.wronskian k n := by ring
    _ = (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) * (-(uNeg k) ^ 2) * CiglerConjecture14.wronskian k n := by
        rw [hkk1]; ring

theorem wishpool_solution : wishpool_target_prop := by
  intro k n hk
  have hws := weightedSquares_eq_wronskian k n
  refine ⟨?_, hws⟩
  rw [hws]
  have hmain := hankel_mul_Vmat_zero k ((k + 1) * n + k)
  have hV0 := det_Vmat_mul k 0 hk
  simp only [mul_zero, zero_add, pow_zero, one_mul] at hV0
  have hVs := det_Vmat_mul_add_k k n hk
  rw [hV0, hVs] at hmain
  have hne : -(uNeg k) ^ 2 ≠ 0 := by
    intro h
    have hsq : uNeg k ^ 2 = 0 := by linear_combination -h
    exact uNeg_ne_zero k (sq_eq_zero_iff.1 hsq)
  -- Sign equality: (-1)^(((k+1)*n + k)*(k+2) + (k+1).choose 2 * (n+1)) = (-1)^((k+1).choose 2 * n + k.choose 2)
  have hsign : (-1 : ℤ[X]) ^ (((k + 1) * n + k) * (k + 2)) *
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + k.choose 2) := by
    rw [← pow_add]
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hev : Even (((k + 1) * n + k) * (k + 2) + k) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(2 * m + 1) * n * (m + 1) + m * (2 * m + 3), ?_⟩; subst hm; ring
      · refine ⟨(m + 1) * n * (2 * m + 3) + (2 * m + 1) * (m + 2), ?_⟩; subst hm; ring
    have hexp : ((k + 1) * n + k) * (k + 2) + (k + 1).choose 2 * (n + 1) =
        (((k + 1) * n + k) * (k + 2) + k) + ((k + 1).choose 2 * n + k.choose 2) := by
      rw [hch]; ring
    rw [hexp, pow_add, hev.neg_one_pow, one_mul]
  have hcancel : (CiglerConjecture14.hankel k 2 ((k + 1) * n + k) -
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + k.choose 2) * CiglerConjecture14.wronskian k n) *
      (-(uNeg k) ^ 2) = 0 := by
    calc (CiglerConjecture14.hankel k 2 ((k + 1) * n + k) -
            (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + k.choose 2) * CiglerConjecture14.wronskian k n) *
            (-(uNeg k) ^ 2)
        = CiglerConjecture14.hankel k 2 ((k + 1) * n + k) * (-(uNeg k) ^ 2) -
            (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + k.choose 2) * (-(uNeg k) ^ 2) *
              CiglerConjecture14.wronskian k n := by ring
      _ = ((-1 : ℤ[X]) ^ (((k + 1) * n + k) * (k + 2)) *
            (-1 : ℤ[X]) ^ ((k + 1).choose 2 * (n + 1)) -
            (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + k.choose 2)) *
            (-(uNeg k) ^ 2) * CiglerConjecture14.wronskian k n := by rw [hmain]; ring
      _ = 0 := by rw [hsign, sub_self, zero_mul, zero_mul]
  have heq : CiglerConjecture14.hankel k 2 ((k + 1) * n + k) =
      (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + k.choose 2) * CiglerConjecture14.wronskian k n := by
    rcases mul_eq_zero.1 hcancel with h0 | hne'
    · exact sub_eq_zero.1 h0
    · exact absurd hne' hne
  rw [heq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
