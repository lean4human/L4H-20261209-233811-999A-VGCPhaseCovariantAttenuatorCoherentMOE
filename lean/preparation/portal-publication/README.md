# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Van Herstraeten–Guha–Cerf Conjecture 2 on coherent inputs for phase-covariant attenuators

## Original statement

    For every transmissivity $\eta\in[0,1]$ and every probability distribution $p$ on the nonnegative integers, does there exist a coherent state $\lvert\alpha\rangle$ with $\alpha\in\mathbb C$ such that, for every input density operator $\rho$,
    $$
    S\bigl(\mathcal M_{\eta,p}(\lvert\alpha\rangle\langle\alpha\rvert)\bigr)
    \le S\bigl(\mathcal M_{\eta,p}(\rho)\bigr)?
    $$

## Source or original work

    Zacharie Van Herstraeten, Saikat Guha and Nicolas J. Cerf, Classical capacity of quantum non-Gaussian attenuator and amplifier channels, arXiv:2312.15623v2 (21 January 2026). Journal publication (2024), DOI 10.1142/S0219749924400033. Section IV.B, Conjecture 2, PDF p. 12. See p. 11 for the Fock-diagonal environment and the mixture of Fock attenuators.

## Definitions and assumptions

    Work on the full one-mode Fock space $H=\ell^2(\mathbb N;\mathbb C)$, with occupations indexed from $0$. An input density operator is positive and has trace one. The environment is $\sigma_p=\sum_{n=0}^{\infty}p_n\lvert n\rangle\langle n\rvert$, with $p_n\ge0$ and $\sum_{n=0}^{\infty}p_n=1$. If $U_\eta$ is the two-mode beam splitter of transmissivity $\eta$, the channel is
    $$
    \mathcal M_{\eta,p}(\rho)=\operatorname{Tr}_2\bigl[U_\eta(\rho\otimes\sigma_p)U_\eta^\dagger\bigr],
    $$
    where $\operatorname{Tr}_2$ discards the environment output. The coherent state is
    $$
    \lvert\alpha\rangle=e^{-|\alpha|^2/2}\sum_{n=0}^{\infty}\frac{\alpha^n}{\sqrt{n!}}\lvert n\rangle.
    $$
    Here $S$ is the von Neumann entropy, with $0\log 0=0$ and $+\infty$ allowed. The comparison ranges over all input density operators, including those with infinite support.

## Source attribution

Authors: Zacharie Van Herstraeten, Saikat Guha, Nicolas J. Cerf

Location: Section IV.B, Conjecture 2, PDF p. 12. See p. 11 for the Fock-diagonal environment and the mixture of Fock attenuators.

Zacharie Van Herstraeten, Saikat Guha and Nicolas J. Cerf proposed Conjecture 2 and supported it with numerical minimization. TrureTuring later formalized a refutation using a balanced attenuator with a mixture of the one- and five-photon environment states. The one-photon input has lower output entropy than every coherent input.

Previous manuscript commit: `d257cc01ba1e8f5f5ee3985eb9ebf3d992a74295`

## 中文题面

对每个透射率 $\eta\in[0,1]$ 和每个非负整数上的概率分布 $p$，是否存在振幅为 $\alpha\in\mathbb C$ 的相干态 $\lvert\alpha\rangle$，使下式对每个输入密度算符 $\rho$ 成立？
$$
S\bigl(\mathcal M_{\eta,p}(\lvert\alpha\rangle\langle\alpha\rvert)\bigr)
\le S\bigl(\mathcal M_{\eta,p}(\rho)\bigr).
$$
