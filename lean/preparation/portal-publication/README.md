# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.14 on Pell-number counts for three classes of Fishburn permutations

## Original statement

    Write a permutation of $[n]=\{1,\ldots,n\}$ as $\pi_1\cdots\pi_n$. It is Fishburn if there are no indices $1\le i<i+1<j\le n$ with $\pi_i=\pi_j+1<\pi_{i+1}$. A permutation avoids a classical pattern if it has no subsequence with the same length and relative order as the pattern. Write $F_n(\tau_1,\ldots,\tau_k)$ for the Fishburn permutations of $[n]$ that avoid all $k$ patterns.
    
    Let $P_0=0$, $P_1=1$ and $P_n=2P_{n-1}+P_{n-2}$ for $n\ge 2$. Egge conjectured that, for every integer $n\ge 1$,
    $$|F_n(321,31452)|=|F_n(321,31524)|=|F_n(321,41523)|=\frac{P_n+P_{n-1}+1}{2}.$$
    
    As a consequence, for every $n\ge 1$ and each pattern $\sigma$ in Table 3, the number of involutions of $[n]$ (permutations $\pi$ with $\pi\circ\pi=\mathrm{id}$) that avoid both $3412$ and $\sigma$ is equal to each of the three Fishburn counts. Egge’s earlier enumeration gives the same Pell-number expression for each such involution count.
    
    The patterns in Table 3 are $3421$, $4312$, $32541$, $52143$, $51432$, $43251$, $25431$, $53214$, $14352$, $15324$, $41325$, $24315$, $21534$, $23154$, $21453$, $31254$, $13542$, $15243$, $42135$, $32415$, $54231$, $53421$.

## Source or original work

    Eric S. Egge, Pattern-Avoiding Fishburn Permutations and Ascent Sequences, arXiv:2208.01484v1 (2022). §10, Conjecture 10.14, p. 37, and Table 3, p. 38. Definitions in §1, pp. 1 and 3. Egge reports verification through $n=16$. Du and Zhang later proved all three Fishburn counts in Theorems 4.4–4.6. Their formulas and Egge’s earlier enumeration of involutions give the Table 3 corollary.

## Definitions and assumptions

    The length is a positive integer. The Fishburn restriction requires adjacent positions and consecutive values as specified above. The classical patterns in both the Fishburn and involution classes use subsequences with arbitrary gaps.
