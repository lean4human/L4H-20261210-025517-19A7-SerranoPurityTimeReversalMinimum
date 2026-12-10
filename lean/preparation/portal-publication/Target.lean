import Mathlib

open scoped BigOperators Matrix

-- Adapted from TrureTuring's PurityTimeReversalOverlapMinimum module at
-- 60e05b8f00446405fcf3d4251896a4c004852ef7.

/-- The qubits in the complementary subsystem. -/
abbrev SerranoPurityMin.Outside {N : ℕ} (A : Finset (Fin N)) : Type :=
  {i : Fin N // i ∉ A}

/-- Combine subsystem configurations into a configuration of all qubits. -/
def SerranoPurityMin.join {N : ℕ} (A : Finset (Fin N))
    (x : A → Fin 2) (z : SerranoPurityMin.Outside A → Fin 2) : Fin N → Fin 2 :=
  (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => Fin 2)).symm (x, z)

/-- The partial trace of the pure state over the complementary qubits. -/
noncomputable def SerranoPurityMin.reducedState {N : ℕ} (A : Finset (Fin N))
    (ψ : (Fin N → Fin 2) → ℂ) : Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  Matrix.of fun x y => ∑ z : SerranoPurityMin.Outside A → Fin 2,
    ψ (SerranoPurityMin.join A x z) * star (ψ (SerranoPurityMin.join A y z))

/-- The Pauli Y matrix in the computational basis. -/
def SerranoPurityMin.pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- The tensor product of Pauli Y on the qubits of A. -/
def SerranoPurityMin.sigmaYTensor {N : ℕ} (A : Finset (Fin N)) :
    Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, SerranoPurityMin.pauliY (x i) (y i)

/-- Time reversal of a reduced density matrix. -/
noncomputable def SerranoPurityMin.timeReversed {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (A → Fin 2) (A → Fin 2) ℂ) : Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  SerranoPurityMin.sigmaYTensor A * ρ.map star * SerranoPurityMin.sigmaYTensor A

/-- Purity plus overlap with the time-reversed reduced state. -/
noncomputable def SerranoPurityMin.purityPlusOverlap {N : ℕ} (A : Finset (Fin N))
    (ψ : (Fin N → Fin 2) → ℂ) : ℝ :=
  let ρ := SerranoPurityMin.reducedState A ψ
  (Matrix.trace (ρ * ρ) + Matrix.trace (ρ * SerranoPurityMin.timeReversed A ρ)).re

/-- The two branches in Eq. (85), written using natural exponents. -/
noncomputable def SerranoPurityMin.conjecturedMin (N k : ℕ) : ℝ :=
  if N < 2 * k then (2 : ℝ) ^ k / 2 ^ N else 2 / 2 ^ k

/-- Conjecture 2 of arXiv:2507.12680v2, including attainment of the lower bound. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N)), 1 ≤ A.card → A.card < N →
    (∀ ψ : (Fin N → Fin 2) → ℂ, ∑ w, ‖ψ w‖ ^ 2 = 1 →
      SerranoPurityMin.conjecturedMin N A.card ≤ SerranoPurityMin.purityPlusOverlap A ψ) ∧
    ∃ ψ : (Fin N → Fin 2) → ℂ, ∑ w, ‖ψ w‖ ^ 2 = 1 ∧
      SerranoPurityMin.purityPlusOverlap A ψ = SerranoPurityMin.conjecturedMin N A.card
