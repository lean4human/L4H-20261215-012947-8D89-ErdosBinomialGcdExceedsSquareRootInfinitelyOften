# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do minimum binomial gcds exceed the square root for infinitely many composite integers? (Erdős Problem 700)

## Original statement

    For a composite integer $n$, let $f(n)=\min_{2\le k\le \lfloor n/2\rfloor}\gcd\!\left(n,\binom{n}{k}\right)$.
    
    Are there infinitely many composite integers $n$ for which $f(n)>\sqrt n$?

## Source or original work

    Paul Erdős and George Szekeres, Some number theoretic problems on binomial coefficients, Australian Mathematical Society Gazette 5 (1978), pp. 97–99. Printed p. 99, equation (8) and the sentence immediately after its examples. Definition on printed p. 98 before equation (6).

## Definitions and assumptions

    The index $k$ is an integer. A composite $n$ is an integer with $n>1$ that is not prime, so the minimum is taken over a nonempty set.

## Source attribution

Authors: Paul Erdős, George Szekeres

Location: Printed p. 99, equation (8) and the sentence immediately after its examples. Definition on printed p. 98 before equation (6). 印本第 99 页式（8）及例子之后的一句。定义见第 98 页式（6）之前。

Paul Erdős and George Szekeres posed the problem. Liam Price reported an affirmative argument produced by GPT 5.6 Sol Pro. Adam Tresmontant independently wrote out an elementary proof. ukniusanqian-alt formalized the latter argument. Erdős 与 Szekeres 提问。Liam Price 报告由 GPT 5.6 Sol Pro 给出的肯定解答。Adam Tresmontant 独立写出初等证明。ukniusanqian-alt 将后者形式化。

Previous manuscript commit: `ee1931aa6adb5e8c35caee82973586dd70c68c0e`

## 中文题名

有无穷多个合数与同行二项式系数的最小公因数严格超过其平方根吗？（Erdős 第 700 题）

## 中文题面

对合数 $n$，令 $f(n)=\min_{2\le k\le \lfloor n/2\rfloor}\gcd\!\left(n,\binom{n}{k}\right)$。

是否有无穷多个合数 $n$ 满足 $f(n)>\sqrt n$？

## 中文假设

下标 $k$ 取整数。合数 $n$ 指大于 $1$ 的非素整数，因此取最小值的集合非空。

## 中文来源说明

Paul Erdős 与 George Szekeres，《关于二项式系数的一些数论问题》，Australian Mathematical Society Gazette，第 5 卷，1978 年，第 97–99 页。印本第 99 页式（8）及例子之后的一句。定义见第 98 页式（6）之前。
