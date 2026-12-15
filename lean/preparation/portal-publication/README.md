# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s upper bound question for the number of planar line-size sequences

## Original statement

    Does there exist an absolute real constant $C>0$ such that for all sufficiently large integers $n$, the number of realizable line-size sequences satisfies $f(n)<\exp(C\sqrt n)$?

## Source or original work

    Paul Erdős, On the combinatorial problems which I would most like to see solved. Combinatorica 1 (1981), 25–42. Section VI, printed page 35, item 2, upper estimate in equation (2).

## Definitions and assumptions

    For a set of $n$ distinct points in $\mathbb{R}^2$, take all distinct affine lines that contain at least two of these points. Record the number of points on each line and sort the resulting list by size, retaining repeated sizes. Let $f(n)$ be the number of different lists realized as the point set varies.

## Source attribution

Authors: Paul Erdős

Location: Section VI, item 2, equation (2) and the following sentence about the difficulty of the upper bound, printed page 35, archive PDF page 12.

Erdős posed the bound for all determined lines. Szemerédi and Trotter proved an upper bound for a larger family of profiles.

Previous manuscript commit: `19d14e28dd5f5422e7926298140d75459cdc8279`

## 中文题名

埃尔德什关于平面直线点数序列数量的上界问题

## 中文题面

是否存在绝对实常数 $C>0$，使得对所有充分大的整数 $n$，可实现的直线点数序列数量满足 $f(n)<\exp(C\sqrt n)$？

## 中文假设

取 $\mathbb{R}^2$ 中任意 $n$ 个互不相同的点。收集经过其中至少两个点的所有不同仿射直线，记录每条直线上这些点的个数，并按大小排序，保留重复值。让点集变化，用 $f(n)$ 表示所得不同列表的数量。

## 中文来源说明

保罗·埃尔德什，《我最希望看到解决的组合数学问题》，Combinatorica 第 1 卷（1981），第 25–42 页。第 VI 节，印刷第 35 页，第 2 项式（2）的上界。

## Mathematical value

This bound determines the order of the exponent in the planar count when combined with the elementary lower bound.

## 中文价值说明

该上界与初等下界结合可确定平面点数谱计数的指数增长阶。
