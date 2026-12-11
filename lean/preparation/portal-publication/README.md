# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classification of beta-invertible order-three anyon symmetries at powers of three

## Original statement

    For every positive exponent $r$, how many equivalence classes of these order-three generators are there, and what explicit matrices represent all the classes?
    
    The Lean target uses the following explicit classification, derived for this registration. Define
    $$J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad C=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},\qquad H=\begin{pmatrix}-1&0\\0&1\end{pmatrix},\qquad T(g)=\begin{pmatrix}-g&-gJ\\-Jg&0\end{pmatrix}.$$
    
    For $r=1$ the three representatives are $T(g)$ for $g=I_2,C,HCH$. For every $r\ge 2$ the seven representatives comprise these three and the four matrices $T(I_2+3^{r-1}X)$ with
    $$X\in\left\{\begin{pmatrix}0&1\\0&0\end{pmatrix},\ \begin{pmatrix}0&-1\\0&0\end{pmatrix},\ \begin{pmatrix}1&0\\0&-1\end{pmatrix},\ J\right\}.$$
    The target requires each listed matrix to be an admissible generator and each admissible generator to be equivalent to exactly one listed representative.

## Source or original work

    Da-Chuan Lu, Zhengdi Sun and Zipei Zhang, Exploring G-ality defects in 2-dim QFTs, version three. Section Five, subsection One, printed page sixty-three, paragraph immediately following the argument based on Equation Five dot Nine. Table Three on the same page records the computed cases.

## Definitions and assumptions

    Let $r$ be any positive integer, let $R=\mathbb Z/3^r\mathbb Z$, and write the anyon module as $R^2\oplus R^2$, with the first component for fluxes and the second for characters. Its quadratic form is
    $$Q(x,y)=x_1y_1+x_2y_2.$$
    
    Let $T$ be an invertible matrix over $R$ preserving $Q$, with $T^3=I_4$ and $T\ne I_4$. For any such matrix $U$, write $\beta(U)$ for its upper-right $2\times2$ block, the map from the second summand to the first. Require that $\beta(T)$ and $\beta(T^2)$ are both invertible.
    
    The equivalence relation is conjugation by an invertible matrix $P$ preserving $Q$ and satisfying $\beta(P)=0$, with the option to replace a generator by its square. Thus $T$ and $U$ represent the same class if some such $P$ satisfies $PTP^{-1}=U$ or $PT^2P^{-1}=U$.
