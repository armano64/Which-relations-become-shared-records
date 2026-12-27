# What failed, what survived and what remains open

[Paper](Shared-Records.pdf) · [Verification](VERIFICATION.md)

These notes collect failed shortcuts and questions that could change the interpretation of the results. The paper states the hypotheses precisely.

## Tempting shortcuts

**Count all information in one place.** Section 14.2 constructs two targets with the same pooled experiment for every erasure probability and every height. The limiting ratio of their best individual reader counts is $25/24$ in the ordered regime at $\beta=0$. Pooling loses the locations of the information. Theorem 14.2 gives a contrasting positive result using a different, deliberately chosen finite observation law.

**Multiply the readers’ success probabilities.** Disjoint links can share hidden endpoints. The raw reports can remain dependent even after the target is specified. [These finite examples](results/records.json) include such dependencies. The proof in Section 4 uses a probabilistic erasure comparison on the joint experiment, preserving the dependence that matters.

**Assume every winner must be a product of signs.** Theorem 2.1 establishes this classification under complete refreshment and its stated time and error scales. Allowing local flips while keeping a system-size-independent spectral gap defeats the argument. For $a>b^3$ and $J=o(M)$ a majority wins by an unbounded factor. Changing the time scale can also restore ties among different questions, as in Theorem 7.1.

**Show only that a majority remembers.** The hidden vote count already explains why a majority is a poor candidate for a two-state Markov chain. The real issue is whether some other widely shared question escapes the obstruction. Sections 8 and 9 first constrain all such questions by disjoint access. A bound on sensitivity then forces many positive spectral weights. The moment matrix converts those weights into an obstruction for every fixed state count.

**Identify many states with a large average memory cost.** For the majority of an odd number $n$ of independent pair votes, the minimal exact classical separator has $n+1$ states. The random bin construction in Theorem 9.7 uses rare fine descriptions and yields exact histories with uniformly bounded stationary entropy. The support size and the entropy need separate arguments.

**Infer a temporal law from one measured correlation.** One arbitrary correlation does not identify a process. Theorem 10.1 needs the extremal value at a sufficiently long fixed delay, the local-turnover model and the specified readership scale. In that regime equality forces a very particular quadratic spectrum. The limiting law then follows from a multivariate central limit theorem.

**Use a fixed bound for the ignored Gaussian degrees.** An error of order $\rho^3$ alone can overwhelm the difference between two nearly tied ranks. Section 11 uses a comparison error weighted by the distance to a chosen cylinder and repeats the comparison after rounding the spectrum. The first-moment part specializes [Galatan’s interpolation](https://arxiv.org/abs/2612.29892). [Heilman’s symmetric Gaussian problem](https://arxiv.org/abs/1511.00382) has a broader parameter range than the one treated here.

**Trust a coarse numerical quadrature near a rank change.** Two lower-resolution evaluations gave inconsistent gaps at the accuracy needed. The [retained test](tests/critical_rank.py) compares 220 and 300 nodes, checks both round endpoints against a different gamma-mixture calculation, and then tests nearby nonround competitors. These comparisons cannot settle optimality over all functions. The proof is analytic.

**Extrapolate one entanglement result to another decision problem.** For a binary target one shared random threshold attains both pointwise bounds at once. For two copies of a particular noisy binary game the classical bound still holds, by a different argument in Section 15. For the triple-valued contexts in Section 16 entanglement can be essential. A third reader forces a strict shortfall even when two can attain the single-reader ceiling.

## What is established and what is new here?

The model draws on spin synchronization, information percolation, redundancy in quantum measurement, lumpability, finite-rank tests for hidden states and Gaussian noise stability. A function of a Markov chain can have memory. Independent microscopic flips, an invisible absolute sign and reliable estimates of comparisons are each familiar phenomena.

The main question for assessment is the combination of a sharp optimization over possible questions with a necessity theorem for the histories of **all** questions reaching the optimal order in a specified regime. Two further results can be assessed on their own terms. Section 11 studies exact Gaussian maximizers near half measure, building on the covariance and rank comparisons of [Liu](https://doi.org/10.5281/zenodo.25314176). Section 15 gives an exact certificate for [Conjecture 4.4 of Escolà-Farràs et al.](https://quantum-journal.org/papers/q-2025-04-15-1706/pdf/#page=12). The literature comparison is evidence about scope. A new proof does not by itself establish who was first.

## Remaining questions

- Can a reader required to answer immediately, with no future measurements, achieve the same advantage? The time-dependent constructions here allow offline processing.
- What are the leading constants for local turnover, and what happens when $a>b^3$ and $J$ and $M$ are comparable?
- Which results survive if a scheduler can see failures before assigning observations? The present allocations are fixed in advance.
- How far does the Gaussian rank classification extend toward large correlations? The numerical trials do not supply a threshold.
- Can a comparable selection and memory theorem be proved on a network without an exact repeated series and parallel construction?

A physical application would also have to identify which observations belong to genuinely separate users, whether they can coordinate, which interventions are possible, and whether the observed dynamics obey the assumed transition law.
