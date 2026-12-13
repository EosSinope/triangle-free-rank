# The exponent of the minimum rank of a triangle-free matrix

We prove the result under both sets of hypotheses in [MathOverflow 266531](https://mathoverflow.net/q/266531). Throughout, rank is taken over $\mathbb R$. Write $f(n)$ for the minimum rank with entries in $\{-1,0,1\}$, diagonal entries 1, and

$$
A_{ij}A_{jk}A_{ki}\ne0 \Longrightarrow i=j=k.
$$

Write $g(n)$ for the corresponding minimum when the entries may be arbitrary reals and the diagonal is only required to be nonzero. We show that both minima have exponent $1/2$.

**Lower bound.** Taking $k=i$ in the condition shows that the entrywise product of $A$ and $A^\mathsf{T}$ is an invertible diagonal matrix. This product is the principal submatrix of $A\otimes A^\mathsf{T}$ on the pairs $(i,i)$. The Kronecker product has rank $\operatorname{rank}(A)^2$. Consequently

$$
\sqrt{n}\le g(n)\le f(n).
$$

**A small example.** Consider the difference between the identity and a cyclic shift,

$$
H=\begin{pmatrix}
1 & -1 & 0 & 0 \\
0 & 1 & -1 & 0 \\
0 & 0 & 1 & -1 \\
-1 & 0 & 0 & 1
\end{pmatrix}.
$$

The off-diagonal entries form a directed four-cycle. A closed walk of length three must therefore stay at one vertex. The kernel consists of constant vectors, so the rank is three. Tensor powers alone give order $4^k$ and rank $3^k$. Their exponent $\log(3)/\log(4)$ exceeds $2/3$, so this operation alone cannot refute the proposed bound. The construction below changes how the terms of a tensor power interact.

**Upper bound strategy.** Start with a signed matrix of order $v>1$ and rank at most $r$. We construct larger matrices whose ratio of log order to log rank is arbitrarily close to or above $1+\tfrac12\log(v)/\log(r)$. Taking the supremum will force the optimal ratio to equal two. A final restriction argument will then give the claimed limit for all orders.

## 1. Break a tensor power into directed pieces

Let $H$ be any admissible signed matrix of order $v>1$ with a factorization of width $r$, so $r\ge2$ by the lower bound. In particular we may take $r$ equal to its rank. Fix a positive integer $k$.

Let $J$ be the all-ones matrix of order $v$. For each row $a$, form two matrices supported in row $a$. The first has a $-1$ where $H_{ab}\ne1$. The second has a $-1$ where $H_{ab}=-1$. All other entries are zero. Call them $D_{a,0}$ and $D_{a,1}$. Both vanish at column $a$ because $H_{aa}=1$. Summing the two matrices over all source letters gives $H-J$.

Let $[v]=\{1,\ldots,v\}$ and take words $s,t\in[v]^k$. For a color $c=(i,a,e)$ with $1\le i\le k$, $a\in[v]$, $e\in\{0,1\}$, put

$$
M_c=H^{\otimes(i-1)}\otimes D_{a,e}\otimes J^{\otimes(k-i)}.
$$

Telescoping one position at a time gives

$$
H^{\otimes k}=J^{\otimes k}+\sum_c M_c.
$$

Each $M_c$ is signed. Since $D_{a,e}$ has at most one nonzero row and $J$ has rank one, the rank of $M_c$ is at most $r^{i-1}\le r^k$. Most importantly, $M_c(s,t)\ne0$ requires $s_i=a$ and $t_i\ne a$. **Two consecutive edges cannot have the same color.**

## 2. Make label collisions rare

There are $T=2vk$ colors. Assign them distinct integer slopes $t_c\in\{0,\ldots,T-1\}$. For positive integers $d,B$, take the set $X$ of points $p=(x,y)$ with $x,y\in\{0,\ldots,B-1\}^d$. For each slope $t$ define

$$
L_t(p)=(\|y\|^2,x+t y).
$$

The squared radius is at most $dB^2$ and each coordinate in the projection is less than $(T+1)B$. The label has at most $m=(dB^2+1)((T+1)B)^d$ possible values. Two distinct points cannot agree at two slopes, by subtraction.

Suppose three distinct points $p,q,z$ agree on their successive pairs at distinct slopes $a,b,c$. Adding the three vector equalities gives

$$
(a-c)y_p+(b-a)y_q=(b-c)y_z.
$$

The three squared norms coincide. Put $u=a-c$ and $w=b-a$. Taking squared norms and rearranging gives

$$
uw\|y_p-y_q\|^2
=(u+w)u\|y_p\|^2+(u+w)w\|y_q\|^2-(u+w)^2\|y_z\|^2=0.
$$

Since $uw\ne0$, we get $y_p=y_q$. Their label equality now gives $x_p=x_q$, a contradiction. This is the equal-radius idea behind Behrend's construction.

## 3. Combine words and points

Index the new matrix by pairs $(s,p)$. Iverson brackets are one when the condition inside holds and zero otherwise. Set

$$
A_{(s,p),(t,q)}=[p=q]+\sum_c M_c(s,t)[L_{t_c}(p)=L_{t_c}(q)].
$$

On every fixed point this recovers $H^{\otimes k}$, giving diagonal entries 1. Between different points, at most one term can contribute. Thus every entry is signed.

For a nonzero cyclic triple product consider the three point coordinates.

* If all coincide, the condition on $H$ applies in each word position, so all three vertices coincide.
* If exactly two coincide, two consecutive edges cross between the same pair of distinct points. They must use the same color, which is impossible.
* If all differ, consecutive colors must differ. All three are then distinct, contradicting the equal-radius argument.

The order is $n=v^k B^{2d}$. The first summand has rank at most $B^{2d}$. For each slope the label equality matrix is an incidence matrix times its transpose, with one column per possible label. Its rank is at most $m$. Each remaining summand is a Kronecker product, so

$$
\operatorname{rank}(A)\le R=B^{2d}+T r^k(dB^2+1)((T+1)B)^d.
$$

Lean proves this with explicit rectangular factors.

## 4. Pay a lower-order cost in the exponent

Take an integer $d\ge 2v$, let $k=d^3$ and put $B=r^{d^2}$. Then $B^d=r^k$ and $T=2vk$. In particular,

$$
n=(vr^2)^{d^3}.
$$

The rank estimate in the preceding section gives

$$
R=r^{2d^3}\big(1+T(dB^2+1)(T+1)^d\big).
$$

We have $d+1\le 2^d\le r^d$ and $T+1\le d^4+1\le(d+1)^4\le r^{4d}$. Also $dB^2+1\le r^{d+2d^2}$. Thus the parenthesis is bounded by

$$
1+r^{4d+d+2d^2+4d^2}\le r^{1+5d+6d^2}\le r^{12d^2}.
$$

It follows that the new signed matrix has rank at most $r^{2d^3+12d^2}$. This is the finite estimate proved in [Size.lean](TriangleFreeRank/Size.lean).

## 5. Take the supremum

Let $b$ be the supremum of $\log v/\log r$ over all pairs $(v,r)$ for which a signed admissible matrix of order $v>1$ has a factorization of width $r>1$.

The identity matrix gives $b\ge 1$. The lower bound forces $b\le2$. Consider any such pair $(v,r)$. Apply the definition of $b$ to the new matrix using its actual rank, then use the rank bound.

$$
d^3(\log v+2\log r)
\le b\,(2d^3+12d^2)\log r .
$$

Divide by $d^3$ and let $d\to\infty$ with the starting matrix fixed. Rearrangement gives

$$
\frac{\log v}{\log r}\le 2b-2 .
$$

This holds for every pair in the supremum. Hence $b\le 2b-2$, which implies $b=2$. In particular, given any $a>1/2$, there is a starting matrix with $\log r<a\log v$. The [formal argument](TriangleFreeRank/Efficiency.lean) removes the error term using the Archimedean property and does not assume the supremum is attained.

## 6. Pass from good orders to all orders

Fix that starting matrix and an arbitrary $n>1$. Choose $q$ such that $v^q\le n<v^{q+1}$. The $(q+1)$-fold tensor power is signed admissible, since the nonzero cyclic product condition holds separately in each coordinate. Any principal submatrix of order $n$ is also signed admissible, and its rank is at most $r^{q+1}$. Therefore

$$
\log f(n)\le(q+1)\log r\le a\log n+\log r.
$$

The last term is constant for this choice of $a$. Combining the bounds gives

$$
\frac12\le\frac{\log g(n)}{\log n}
\le\frac{\log f(n)}{\log n}
\le a+\frac{\log r}{\log n}.
$$

As $a>1/2$ was arbitrary, both ratios tend to $1/2$. Equivalently $f(n)=n^{1/2+o(1)}$ and $g(n)=n^{1/2+o(1)}$. In particular $f(n)^3<n^2$ for all sufficiently large $n$. These statements are proved in [Results.lean](TriangleFreeRank/Results.lean).

## Sources and context

- [MathOverflow 266531](https://mathoverflow.net/q/266531) poses the rank question. [Left to Solve](https://lefttosolve.com/p/mo-266531) formalizes the proposed inequality for real matrices.
- [Friesen, Hamed, Lee and Theis, *Fooling sets and rank*](https://arxiv.org/abs/1208.2920) study the two-cycle condition. The elementary diagonal argument already gives a square-root lower bound under that condition alone.
- The equal-radius argument follows the geometric idea in Behrend, [*On Sets of Integers Which Contain No Three Terms in Arithmetical Progression*](https://doi.org/10.1073/pnas.32.12.331) (1946). Including the squared radius in each label lets us use the full box.
- [Lu, Wu and Zhou, *Triangle-free Rank–Ramsey graphs from ordered incidence lifts*](https://arxiv.org/abs/2610.22902) use layers in a related undirected rank problem. The directed construction here expands a tensor power and restricts its summands by projections.
- [Left to Solve PR #272058](https://github.com/lefttosolve2/open-math-agents/pull/272058) gives the finite example that motivated the general construction. This development proves the limiting statements independently of the PR and its review status.
