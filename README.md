# Krawtchouk permanents through matrix size twenty one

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Which Krawtchouk matrices have zero permanent?

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A397/A397445.seq

Paper 6b2bb0095291bc5a93a940a7 / 3 / root

SHA-256: 536e3a7192869b59b2fc9fb7b60ffe603c756de07ce0c2e29e33a7ae6d83d152

Stefano Spezia, OEIS A397445, revision fifteen, lines two through six and twelve through twenty five, the data and the four displayed matrices. The offset is on line thirty two.

%S A397445 1,1,0,0,24,32,0,0,-8883840,-250675200,0,0,-14604025724682240,
%T A397445 292718885826099937280,0,0,279549743774208227086317226131456,
%U A397445 3675745848073184804005233540559011840,0,0,7627800343162470610551615645522436123639409213964288,9835850520212342615759816040579413208770643952444693807104
%N A397445 a(n) is the permanent of the n X n Krawtchouk matrix.
%C A397445 The n X n Krawtchouk matrix M(n) is defined by M(i,j,n) = C(n-1,i-1)*hypergeom([1-i, 1-j], [1-n], 2), with 1 <= i,j <= n.
%H A397445 Wikipedia, <a href="https://en.wikipedia.org/wiki/Krawtchouk_matrices">Krawtchouk matrices</a>
%H A397445 Wolfram Function Repository, <a href="https://resources.wolframcloud.com/FunctionRepository/resources/KrawtchoukMatrix/">KrawtchoukMatrix</a>, 2023.
%F A397445 det(M(n)) = A057077(n)*A006125(n).
%F A397445 Tr(M(n)) = A077957(n-1), where Tr denotes the trace.
%F A397445 Conjecture: a(n) = 0 iff n is congruent to {2, 3} mod 4 (cf. A042964).
%e A397445 a(1) = 1:
%e A397445   [1]
%e A397445 a(2) = 0:
%e A397445   [1,  1]
%e A397445   [1, -1]
%e A397445 a(3) = 0:
%e A397445   [1,  1,  1]
%e A397445   [2,  0, -2]
%e A397445   [1, -1,  1]
%e A397445 a(4) = 24:
%e A397445   [1,  1,  1,  1]
%e A397445   [3,  1, -1, -3]
%e A397445   [3, -1, -1,  3]
%e A397445   [1, -1,  1, -1]
