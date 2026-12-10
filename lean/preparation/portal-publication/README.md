# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Serrano-Ensástiga–Giraud–Martin Conjecture 2 on the minimum of purity plus time-reversal overlap

## Original statement

    For every bipartition $A\mid\bar A$ of an $N$-qubit system with $1\le k=|A|<N$, let $|\psi\rangle\in(\mathbb C^2)^{\otimes N}$ be a unit vector. Write $\rho_A=\operatorname{Tr}_{\bar A}(|\psi\rangle\langle\psi|)$ for its reduced density matrix. Let $\sigma_y$ be the Pauli $Y$ matrix, let $\overline{\rho_A}$ denote entrywise complex conjugation in the computational basis, and define
    $$
    \widetilde{\rho}_A=\sigma_y^{\otimes k}\,\overline{\rho_A}\,\sigma_y^{\otimes k},
    \qquad
    R_{\rho_A}=\operatorname{Tr}(\rho_A\widetilde{\rho}_A).
    $$
    
    Prove that for each such bipartition, the minimum over all unit vectors is
    $$
    \min_{\|\psi\|=1}\bigl(\operatorname{Tr}(\rho_A^2)+R_{\rho_A}\bigr)
    =\begin{cases}
    2^{k-N} & \text{if }2k>N,\\
    2^{1-k} & \text{if }2k\le N.
    \end{cases}
    $$
    
    Thus the stated value must bound the sum from below for every pure state, and some pure state must attain it.

## Source or original work

    Serrano-Ensástiga, Giraud and Martin posed this minimum formula as Conjecture 2 in arXiv:2507.12680v2, p. 12, Eq. (85).

## Definitions and assumptions

    $A$ and its complement $\bar A$ are nonempty, so $1\le k=|A|<N$. A pure state is represented by a unit vector in $(\mathbb C^2)^{\otimes N}$. Time reversal uses entrywise complex conjugation in the computational basis.
