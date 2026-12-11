import Mathlib

open scoped BigOperators ComplexOrder Matrix

abbrev GraydonChannelMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev GraydonChannelMap (d : ℕ) := GraydonChannelMatrix d →ₗ[ℂ] GraydonChannelMatrix d

def graydonAmplification {d : ℕ} (Phi : GraydonChannelMap d) (n : ℕ)
    (X : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ :=
  fun p q =>
    ∑ ij : Fin d × Fin d,
      Phi (Matrix.single ij.1 ij.2 1) p.1 q.1 * X (ij.1, p.2) (ij.2, q.2)

def graydonCPTP {d : ℕ} (Phi : GraydonChannelMap d) : Prop :=
  (∀ (n : ℕ), 0 < n → ∀ X : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ,
    X.PosSemidef → (graydonAmplification Phi n X).PosSemidef) ∧
  ∀ X, Matrix.trace (Phi X) = Matrix.trace X

noncomputable def graydonNormalizedChoi {d : ℕ} (Phi : GraydonChannelMap d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((d : ℂ)⁻¹) •
    (fun p q : Fin d × Fin d => Phi (Matrix.single p.2 q.2 1) p.1 q.1)

def graydonColIdentity (d : ℕ) (p : Fin d × Fin d) : ℂ :=
  if p.1 = p.2 then 1 else 0

def graydonStochastic {d : ℕ} (Phi : GraydonChannelMap d) : Prop :=
  graydonCPTP Phi ∧ ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
    graydonNormalizedChoi Phi *ᵥ graydonColIdentity d = (lam : ℂ) • graydonColIdentity d

/-- The trace norm by finite-dimensional unitary duality. -/
noncomputable def graydonTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ U : Matrix ι ι ℂ, U * U.conjTranspose = 1 ∧
    r = (Matrix.trace (U * X)).re}

noncomputable def graydonDiamondDistanceFromIdentity {d : ℕ}
    (Phi : GraydonChannelMap d) : ℝ :=
  (1 / 2 : ℝ) * sSup {r : ℝ |
    ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      graydonTraceNorm X ≤ 1 ∧
      r = graydonTraceNorm (graydonAmplification (Phi - LinearMap.id) d X)}

noncomputable def graydonProcessInfidelity {d : ℕ} (Phi : GraydonChannelMap d) : ℝ :=
  1 - (Matrix.trace
    ((graydonNormalizedChoi (LinearMap.id : GraydonChannelMap d)).conjTranspose *
      graydonNormalizedChoi Phi)).re

def wishpool_target_prop : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ Phi : GraydonChannelMap d,
    graydonCPTP Phi ∧ ¬ graydonStochastic Phi ∧
    graydonDiamondDistanceFromIdentity Phi = graydonProcessInfidelity Phi
