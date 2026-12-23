# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Krawtchouk permanents through matrix size twenty one

## Original statement

    For a nonnegative integer $n$, let $K_n$ be the integer matrix with rows and columns numbered from $0$ to $n-1$. Its entry in row $i$ and column $j$ is the coefficient of $x^i$ in
    $$(1+x)^{n-1-j}(1-x)^j.$$
    Use the empty matrix when $n=0$.
    
    Write $a(n)$ for its permanent, the sum over all permutations $\sigma$ of the products $\prod_{i=0}^{n-1}(K_n)_{i,\sigma(i)}$, without permutation signs. Set $a(0)=1$.
    
    The values through size twenty one are given below. Spaces within a number separate groups of digits.
    
    $a(0)=$ 1  
    $a(1)=$ 1  
    $a(2)=$ 0  
    $a(3)=$ 0  
    $a(4)=$ 24  
    $a(5)=$ 32  
    $a(6)=$ 0  
    $a(7)=$ 0  
    $a(8)=$ -8 883840  
    $a(9)=$ -250 675200  
    $a(10)=$ 0  
    $a(11)=$ 0  
    $a(12)=$ -14604 025724 682240  
    $a(13)=$ 292 718885 826099 937280  
    $a(14)=$ 0  
    $a(15)=$ 0  
    $a(16)=$ 279 549743 774208 227086 317226 131456  
    $a(17)=$ 3 675745 848073 184804 005233 540559 011840  
    $a(18)=$ 0  
    $a(19)=$ 0  
    $a(20)=$ 7627 800343 162470 610551 615645 522436 123639 409213 964288  
    $a(21)=$ 9835 850520 212342 615759 816040 579413 208770 643952 444693 807104
    
    The first four nonempty matrices and their permanents are
    
    $$K_1=\begin{pmatrix}1\end{pmatrix},\quad a(1)=1.$$
    
    $$K_2=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\quad a(2)=0.$$
    
    $$K_3=\begin{pmatrix}1&1&1\\2&0&-2\\1&-1&1\end{pmatrix},\quad a(3)=0.$$
    
    $$K_4=\begin{pmatrix}1&1&1&1\\3&1&-1&-3\\3&-1&-1&3\\1&-1&1&-1\end{pmatrix},\quad a(4)=24.$$

## Source or original work

    Stefano Spezia gave the table through size twenty in revision two, the matrices in revision four and the last entry in revision nine. The two programs in the entry print only through size seventeen.

## Definitions and assumptions

    Both ends of the range are included. The signs of the entries are retained even though permutation signs are omitted.
