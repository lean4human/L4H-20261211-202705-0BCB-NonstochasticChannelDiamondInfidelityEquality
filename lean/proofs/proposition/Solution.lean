import Target

open scoped BigOperators ComplexOrder Matrix

private def Gray.flip : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private def Gray.flipAncilla (n : ℕ) : Fin 2 × Fin n ≃ Fin 2 × Fin n :=
  Equiv.prodCongr Gray.flip (Equiv.refl (Fin n))

private theorem Gray.flip_invol (x : Fin 2) : Gray.flip (Gray.flip x) = x := by
  fin_cases x <;> decide

private theorem Gray.flipAncilla_invol {n : ℕ} (x : Fin 2 × Fin n) :
    Gray.flipAncilla n (Gray.flipAncilla n x) = x := by
  exact Prod.ext (Gray.flip_invol x.1) rfl

private theorem Gray.flip_ne (x : Fin 2) : Gray.flip x ≠ x := by
  fin_cases x <;> decide

private def Gray.channel : GraydonChannelMap 2 where
  toFun A := A.submatrix Gray.flip Gray.flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem Gray.select (a b : Fin 2) (F : Fin 2 → Fin 2 → ℂ) :
    (∑ ij : Fin 2 × Fin 2, Matrix.single ij.1 ij.2 1 a b * F ij.1 ij.2) = F a b := by
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro p _ hp
    rw [Matrix.single_apply]
    split_ifs with h
    · exact (hp (Prod.ext h.1 h.2)).elim
    · simp
  · simp

private theorem Gray.amplify (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    graydonAmplification Gray.channel n X = X.submatrix (Gray.flipAncilla n) (Gray.flipAncilla n) := by
  ext p q
  change (∑ ij : Fin 2 × Fin 2, Matrix.single ij.1 ij.2 1 (Gray.flip p.1) (Gray.flip q.1) *
    X (ij.1, p.2) (ij.2, q.2)) = X (Gray.flip p.1, p.2) (Gray.flip q.1, q.2)
  exact Gray.select (Gray.flip p.1) (Gray.flip q.1) (fun a b => X (a, p.2) (b, q.2))

private theorem Gray.amplify_sub (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    graydonAmplification (Gray.channel - LinearMap.id) n X =
      X.submatrix (Gray.flipAncilla n) (Gray.flipAncilla n) - X := by
  rw [← Gray.amplify]
  ext p q
  simp only [graydonAmplification, LinearMap.sub_apply, LinearMap.id_apply, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib]
  have h := Gray.select p.1 q.1 (fun a b => X (a, p.2) (b, q.2))
  exact congrArg (fun r => (∑ ij : Fin 2 × Fin 2,
    Gray.channel (Matrix.single ij.1 ij.2 1) p.1 q.1 * X (ij.1, p.2) (ij.2, q.2)) - r) h

private theorem Gray.trace_perm {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (A : Matrix ι ι ℂ) :
    (A.submatrix e e).trace = A.trace := by
  exact e.sum_comp fun i => A i i

private theorem Gray.cptp : graydonCPTP Gray.channel := by
  constructor
  · intro n _ X hX
    rw [Gray.amplify]
    exact hX.submatrix _
  · exact Gray.trace_perm Gray.flip

private theorem Gray.row_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U * U.conjTranspose = 1) (i j : ι) : ‖U i j‖ ≤ 1 := by
  have hs : ∑ k, ‖U i k‖ ^ 2 = 1 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => (A i i).re) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
      Complex.one_re, Complex.re_sum, Complex.sq_norm] at h ⊢
    convert h using 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hb : ‖U i j‖ ^ 2 ≤ ∑ k, ‖U i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hs] at hb
  nlinarith [norm_nonneg (U i j)]

private def Gray.values {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : Set ℝ :=
  {r | ∃ U : Matrix ι ι ℂ, U * U.conjTranspose = 1 ∧ r = (Matrix.trace (U * X)).re}

private theorem Gray.values_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (Gray.values X).Nonempty := by
  exact ⟨_, 1, by simp, rfl⟩

private theorem Gray.values_bdd {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    BddAbove (Gray.values X) := by
  refine ⟨∑ i, ∑ j, ‖X j i‖, ?_⟩
  rintro r ⟨U, hU, rfl⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    (U i j * X j i).re ≤ ‖U i j * X j i‖ := Complex.re_le_norm _
    _ = ‖U i j‖ * ‖X j i‖ := norm_mul _ _
    _ ≤ ‖X j i‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (Gray.row_entry hU i j) (norm_nonneg (X j i))

private theorem Gray.trace_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X U : Matrix ι ι ℂ) (hU : U * U.conjTranspose = 1) :
    (U * X).trace.re ≤ graydonTraceNorm X :=
  le_csSup (Gray.values_bdd X) ⟨U, hU, rfl⟩

private theorem Gray.norm_diff_le {n : ℕ}
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hX : graydonTraceNorm X ≤ 1) :
    graydonTraceNorm (X.submatrix (Gray.flipAncilla n) (Gray.flipAncilla n) - X) ≤ 2 := by
  apply csSup_le (Gray.values_nonempty _)
  rintro r ⟨U, hU, rfl⟩
  let e := Gray.flipAncilla n
  have hPerm : U.submatrix e e * (U.submatrix e e).conjTranspose = 1 := by
    change U.submatrix e e * U.conjTranspose.submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]
  have hNeg : (-U) * (-U).conjTranspose = 1 := by simpa using hU
  have htrace :
      (U * X.submatrix e e).trace = (U.submatrix e e * X).trace := by
    rw [← Gray.trace_perm e (U * X.submatrix e e)]
    congr 1
    rw [← Matrix.submatrix_mul_equiv _ _ e e e]
    congr 1
    ext p q
    simp only [Matrix.submatrix_apply, e, Gray.flipAncilla_invol]
  rw [show (U * (X.submatrix e e - X)).trace.re =
      (U.submatrix e e * X).trace.re + ((-U) * X).trace.re by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re, htrace, neg_mul, Matrix.trace_neg,
      Complex.neg_re, sub_eq_add_neg]]
  linarith [Gray.trace_le_norm X _ hPerm, Gray.trace_le_norm X _ hNeg]

private abbrev Gray.Pair := Fin 2 × Fin 2

private theorem Gray.choi_flip (p q : Gray.Pair) :
    graydonNormalizedChoi Gray.channel p q =
      if Gray.flip p.1 = p.2 ∧ Gray.flip q.1 = q.2 then (2 : ℂ)⁻¹ else 0 := by
  change (2 : ℂ)⁻¹ * Matrix.single p.2 q.2 1 (Gray.flip p.1) (Gray.flip q.1) = _
  rw [Matrix.single_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem Gray.choi_id (p q : Gray.Pair) :
    graydonNormalizedChoi (LinearMap.id : GraydonChannelMap 2) p q =
      if p.1 = p.2 ∧ q.1 = q.2 then (2 : ℂ)⁻¹ else 0 := by
  change (2 : ℂ)⁻¹ * Matrix.single p.2 q.2 1 p.1 q.1 = _
  rw [Matrix.single_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem Gray.not_stochastic : ¬ graydonStochastic Gray.channel := by
  rintro ⟨_, lam, hpos, _, hvec⟩
  have h := congrFun hvec ((0, 0) : Gray.Pair)
  simp [Matrix.mulVec, dotProduct, Gray.choi_flip, Gray.flip_ne, graydonColIdentity] at h
  exact (ne_of_gt hpos) (by exact_mod_cast h.symm)

private theorem Gray.infidelity : graydonProcessInfidelity Gray.channel = 1 := by
  unfold graydonProcessInfidelity
  have hz : (graydonNormalizedChoi (LinearMap.id : GraydonChannelMap 2)).conjTranspose *
      graydonNormalizedChoi Gray.channel = 0 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.conjTranspose_apply, Gray.choi_id, Gray.choi_flip]
    by_cases h : j.1 = j.2
    · have he : Gray.flip j.1 ≠ j.2 := h ▸ Gray.flip_ne j.1
      simp [he]
    · simp [h]
  simp [hz]

private def Gray.p0 : Gray.Pair := (0, 0)
private def Gray.p1 : Gray.Pair := (1, 0)

private theorem Gray.swap_single :
    (Matrix.single Gray.p0 Gray.p0 (1 : ℂ)).submatrix (Gray.flipAncilla 2) (Gray.flipAncilla 2) =
      Matrix.single Gray.p1 Gray.p1 1 := by
  have he (p : Gray.Pair) : Gray.p0 = Gray.flipAncilla 2 p ↔ Gray.p1 = p := by
    have hp : Gray.flipAncilla 2 Gray.p1 = Gray.p0 := by decide
    rw [← hp, Equiv.apply_eq_iff_eq]
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.single_apply, he]

private theorem Gray.single_le_one : graydonTraceNorm (Matrix.single Gray.p0 Gray.p0 (1 : ℂ)) ≤ 1 := by
  apply csSup_le (Gray.values_nonempty _)
  rintro r ⟨U, hU, rfl⟩
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using
    (Complex.re_le_norm (U Gray.p0 Gray.p0)).trans (Gray.row_entry hU _ _)

private def Gray.sign (p : Gray.Pair) : ℂ := if p = Gray.p0 then -1 else 1

private theorem Gray.unitary_sign :
    Matrix.diagonal Gray.sign * (Matrix.diagonal Gray.sign).conjTranspose = 1 := by
  have hstar : (Matrix.diagonal Gray.sign).conjTranspose = Matrix.diagonal Gray.sign := by
    ext p q
    by_cases h : p = q
    · subst q
      by_cases h0 : p = Gray.p0 <;> simp [Gray.sign, h0]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  rw [hstar, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases h : p = q
  · subst q
    by_cases h0 : p = Gray.p0 <;> simp [Gray.sign, h0]
  · simp [h]

private theorem Gray.witness_norm :
    2 ≤ graydonTraceNorm (Matrix.single Gray.p1 Gray.p1 (1 : ℂ) - Matrix.single Gray.p0 Gray.p0 1) := by
  have hp : Gray.p1 ≠ Gray.p0 := by decide
  have h := Gray.trace_le_norm
    (Matrix.single Gray.p1 Gray.p1 (1 : ℂ) - Matrix.single Gray.p0 Gray.p0 1)
    (Matrix.diagonal Gray.sign) Gray.unitary_sign
  norm_num [mul_sub, Matrix.trace_sub, Matrix.trace_mul_single, Gray.sign, hp] at h
  exact h

private theorem Gray.diamond : graydonDiamondDistanceFromIdentity Gray.channel = 1 := by
  unfold graydonDiamondDistanceFromIdentity
  let values : Set ℝ := {r | ∃ X : Matrix Gray.Pair Gray.Pair ℂ, graydonTraceNorm X ≤ 1 ∧
    r = graydonTraceNorm (graydonAmplification (Gray.channel - LinearMap.id) 2 X)}
  change (1 / 2 : ℝ) * sSup values = 1
  let X := Matrix.single Gray.p0 Gray.p0 (1 : ℂ)
  have hX : graydonTraceNorm X ≤ 1 := Gray.single_le_one
  have hmem : graydonTraceNorm (graydonAmplification (Gray.channel - LinearMap.id) 2 X) ∈ values :=
    ⟨X, hX, rfl⟩
  have hupper : ∀ r ∈ values, r ≤ 2 := by
    rintro r ⟨A, hA, rfl⟩
    rw [Gray.amplify_sub]
    exact Gray.norm_diff_le A hA
  have hu := csSup_le (Set.nonempty_of_mem hmem) hupper
  have hl := le_csSup (show BddAbove values from ⟨2, hupper⟩) hmem
  rw [Gray.amplify_sub, Gray.swap_single] at hl
  rw [le_antisymm hu (Gray.witness_norm.trans hl)]
  norm_num

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨2, by decide, Gray.channel, Gray.cptp, Gray.not_stochastic,
    Gray.diamond.trans Gray.infidelity.symm⟩
