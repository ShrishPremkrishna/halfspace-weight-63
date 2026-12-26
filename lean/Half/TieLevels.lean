import Half.Matching

/-! # Directional lower bounds and averaging over tie levels -/

namespace Halfspace.G
open Real Finset Y.Matching
noncomputable section
variable {n m l h k q : ℕ}

lemma cs_four (a b c d x y z w : ℝ) :
    a*x + b*y + c*z + d*w ≤
      √(a^2+b^2+c^2+d^2) * √(x^2+y^2+z^2+w^2) := by
  have he := (le_abs_self _).trans (abs_dot_le ![a,b,c,d] ![x,y,z,w])
  simp only [dot, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero] at he
  simpa [sq,add_assoc] using he

lemma joint_szarek (v : Fin m → ℝ) (u : Fin l → ℝ) (b : Fin q → ℝ) (s r : ℝ) :
    √((s+r)^2 + dot v v + dot u u + dot b b) / √2 ≤
      Ex fun x => Ex fun y => shifted b (s + lin v x + (r + lin u y)) := by
  let a := Fin.append (Fin.append v u) b
  have ha : dot a a = dot v v + dot u u + dot b b := by
    unfold a; rw [dot_split,front_append,back_append,dot_split,front_append,back_append]
  have hh := shifted_lower a (s+r)
  rw [ha, shifted, triple_mean (h := m) (k := l) (q := q)] at hh
  rw [show (s+r)^2 + dot v v + dot u u + dot b b =
      (s+r)^2 + (dot v v + dot u u + dot b b) by ring]
  refine hh.trans_eq (Ex_congr fun x => Ex_congr fun y => Ex_congr fun z => ?_)
  unfold a
  rw [lin_triple, front_append, front_append, back_append, back_append]
  congr 1
  ring

def mag (a b c d : ℝ) := √(a^2+b^2+c^2+d^2)

lemma point_support (v : Fin m → ℝ) (u : Fin l → ℝ) (b : Fin q → ℝ) (s r : ℝ)
    (A B C D : ℝ) :
    A*|s+r|/√2 + B*√(dot v v)/√2 + C*√(dot u u)/√2 + D*√(dot b b)/√2 ≤
      mag A B C D * Ex (fun x => Ex fun y => shifted b (s + lin v x + (r + lin u y))) := by
  have h1 := cs_four A B C D |s+r| (√(dot v v)) (√(dot u u)) (√(dot b b))
  rw [sq_abs, sq_sqrt (dot_self_nonneg _), sq_sqrt (dot_self_nonneg _),
    sq_sqrt (dot_self_nonneg _)] at h1
  unfold mag
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (joint_szarek v u b s r) (sqrt_nonneg _))
  rw [← add_div, ← add_div, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma avg_abs {F : Perm n → ℝ} : |avg F| ≤ avg (fun σ => |F σ|) := by
  simp only [avg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

lemma double_law (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ)
    (x : Cube h) (y : Cube k) {s : Perm h → ℝ} {r : Perm k → ℝ}
    {P : Perm h → Fin m → ℝ} {Q : Perm k → Fin l → ℝ}
    (hp : Matching v x m s P) (hq : Matching u y l r Q) :
    avg (fun σ => avg fun τ => shifted b (lin v (shuffle σ x) + lin u (shuffle τ y))) =
      avg (fun σ => avg fun τ => Ex fun z => Ex fun t =>
        shifted b (s σ + lin (P σ) z + (r τ + lin (Q τ) t))) := by
  rw [hp.law (fun c => avg (fun τ => shifted b (c + lin u (shuffle τ y))))]
  refine avg_congr fun σ => ?_
  rw [← ex_avg]
  exact Ex_congr fun z => hq.law (fun c => shifted b (s σ + lin (P σ) z + c))

lemma slice_support (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ)
    (x : Cube h) (y : Cube k) (ht : value x y = 0)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (D : ℝ) :
    A*(|total x| * |δ v u|/√2) +
      B*((h-|total x|)*lengthC v/(2*h-2)) +
      C*((k-2*|total x|)*lengthC u/(2*k-2)) +
      D*(√(dot b b)/√2) ≤ mag A B C D *
      avg (fun σ => avg fun τ => shifted b (lin v (shuffle σ x) + lin u (shuffle τ y))) := by
  obtain ⟨m,s,P,hp⟩ := matching v x
  obtain ⟨l,r,Q,hq⟩ := matching u y
  rw [double_law v u b x y hp hq]
  have h1 := avg_mono (fun σ => avg_mono (fun τ =>
    point_support (P σ) (Q τ) b (s σ) (r τ) A B C D))
  simp only [avg_add, avg_div, avg_mul, avg_const] at h1
  have hy : total y = -(2 * total x) := by unfold value at ht; linarith
  have h2 := (avg_abs (F := fun σ => avg (fun τ => s σ + r τ))).trans
    (avg_mono fun σ => avg_abs (F := fun τ => s σ + r τ))
  simp only [avg_add, avg_const, hp.first, hq.first, hy] at h2
  rw [show μ v * total x + μ u * -(2*total x) = total x * δ v u by unfold δ; ring,
    abs_mul] at h2
  have h3 (z d b : ℝ) : z*b / (2*d-2) = z*b / (√2*(d-1))/√2 := by
    rw [div_div, show √(2:ℝ)*(d-1)*√2 = 2*d-2 by
      linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        congrArg (fun r => r*d) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]]
  have h4 := hq.energy
  rw [hy, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h4
  rw [h3 _ h, h3 _ k, ← mul_div_assoc, ← mul_div_assoc B, ← mul_div_assoc C, ← mul_div_assoc D]
  refine le_trans ?_ h1
  gcongr
  exact hp.energy

end
end Halfspace.G

namespace Halfspace.G
open Real Finset Y.Matching
noncomputable section
variable {h k q : ℕ}

lemma tie_support (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (D : ℝ) :
    A*(tieFirst h k * |δ v u|/√2) +
    B*((h*tieMass h k - tieFirst h k)*lengthC v/(2*h-2)) +
    C*((k*tieMass h k - 2*tieFirst h k)*lengthC u/(2*k-2)) +
    D*(tieMass h k * √(dot b b)/√2) ≤ mag A B C D * tieAbs v u b := by
  let p (x : Cube h) (y : Cube k) : ℝ := if value x y = 0 then 1 else 0
  let j (x : Cube h) (y : Cube k) : ℝ := if value x y = 0 then |total x| else 0
  have hp : Ex (fun x => Ex (p x)) = tieMass h k := (block_formula h k (fun _ s => if s = 0 then 1 else 0)).symm
  have hj : Ex (fun x => Ex (j x)) = tieFirst h k := (block_formula h k (fun i s => if s = 0 then |i| else 0)).symm
  have he (x : Cube h) (y : Cube k) :
      A*(j x y * |δ v u|/√2) +
      B*((h*p x y - j x y)*lengthC v/(2*h-2)) +
      C*((k*p x y - 2*j x y)*lengthC u/(2*k-2)) +
      D*(p x y * √(dot b b)/√2) ≤ mag A B C D *
      (if value x y = 0 then
        avg (fun σ => avg fun τ => shifted b (lin v (shuffle σ x) + lin u (shuffle τ y)))
        else 0) := by
    by_cases hx : value x y = 0
    · simpa only [p,j,ite_eq_left hx,mul_one,one_mul] using slice_support v u b x y hx ha hb hc D
    · simp [hx,p,j]
  have h1 := Ex_mono fun x => Ex_mono (he x)
  simp only [Ex_add, Ex_mul_left, Ex_div, Ex_mul_right, Ex_sub, hp, hj] at h1
  rw [avg_tie]
  exact h1

lemma total_le (x : Cube h) : |total x| ≤ h := by
  rw [total, lin_one, abs_le]
  have h0 : (#{i | x i = true} : ℝ) ≤ h := by
    exact_mod_cast (show #{i | x i = true} ≤ h by simpa using card_le_univ (univ.filter fun i => x i = true))
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (#{i | x i = true})]

lemma tie_bounds (h k : ℕ) :
    0 ≤ tieFirst h k ∧ tieFirst h k ≤ h*tieMass h k ∧ 2*tieFirst h k ≤ k*tieMass h k := by
  rw [tieFirst,tieMass,block_formula,block_formula]
  refine ⟨Ex_nonneg fun x => Ex_nonneg fun y => by split <;> positivity, ?_, ?_⟩
  · simp only [← Ex_mul_left]
    refine Ex_mono fun x => Ex_mono fun y => ?_
    split_ifs <;> simp [total_le]
  · simp only [← Ex_mul_left]
    refine Ex_mono fun x => Ex_mono fun y => ?_
    split_ifs with ht
    · have he : total y = -(2 * total x) := by unfold value at ht; linarith
      have hl := total_le y
      rwa [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← mul_one (k:ℝ)] at hl
    · simp

lemma tie_sq (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) :
    (tieFirst h k * |δ v u|/√2)^2 +
    ((h*tieMass h k - tieFirst h k)*lengthC v/(2*h-2))^2 +
    ((k*tieMass h k - 2*tieFirst h k)*lengthC u/(2*k-2))^2 +
    (tieMass h k * √(dot b b)/√2)^2 ≤ tieAbs v u b ^ 2 := by
  obtain ⟨hj,hh,hk⟩ := tie_bounds h k
  let A := tieFirst h k * |δ v u|/√2
  let B := (h*tieMass h k - tieFirst h k)*lengthC v/(2*h-2)
  let C := (k*tieMass h k - 2*tieFirst h k)*lengthC u/(2*k-2)
  let D := tieMass h k * √(dot b b)/√2
  have hb : 0 ≤ B := by
    cases h with
    | zero => norm_num at hh; simp [B,show tieFirst 0 k = 0 by linarith]
    | succ h =>
      apply div_nonneg (mul_nonneg (sub_nonneg.mpr hh) (lengthC_nonneg _))
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hc : 0 ≤ C := by
    cases k with
    | zero => norm_num at hk; simp [C,show tieFirst h 0 = 0 by linarith]
    | succ k =>
      apply div_nonneg (mul_nonneg (sub_nonneg.mpr hk) (lengthC_nonneg _))
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht := tie_support v u b (A := A) (by unfold A; positivity) hb hc D
  change A*A + B*B + C*C + D*D ≤ mag A B C D * tieAbs v u b at ht
  rw [← sq, ← sq, ← sq, ← sq] at ht
  let Z := A^2+B^2+C^2+D^2
  have hz : 0 ≤ Z := by unfold Z; positivity
  change Z ≤ √Z * tieAbs v u b at ht
  change Z ≤ tieAbs v u b ^ 2
  have h2 := pow_le_pow_left₀ hz ht 2
  rw [mul_pow, sq_sqrt hz] at h2
  rcases hz.eq_or_lt with hh | hh
  · rw [← hh]; positivity
  · exact le_of_mul_le_mul_left (by linarith) hh

end
end Halfspace.G
