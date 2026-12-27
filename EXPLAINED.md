# When can a relationship act like a thing?

[Read the paper](Shared-Records.pdf) · [How the work was checked](VERIFICATION.md)

Imagine two people in separate rooms trying to decide whether two hidden switches agree. Neither person can see the switches. The first person gets two reports along an upper route, **same** followed by **different**. The second gets reports along another route, **different** followed by **same**. Each counts one change. Both conclude that the endpoints differ.

Reverse every switch in the network. None of the reports changes. Even if you gather all the reports, you have no way to tell which way the first switch points. The relationship is accessible while the two individual positions remain hidden.

This is one precise sense in which a relationship can become a usable part of a larger system. A device in either room can now act on the same bit. How much can go wrong if those devices are built from unreliable parts?

## Three questions that are easy to confuse

1. **Can someone find out?** Give one reader all the measurements.
2. **Can separate places use the same fact?** Divide the measurements in advance. Nobody can pass their observations to anyone else. Require every reader to be right at the same time.
3. **Can the fact predict its own future?** Remove the microscopic description and see what information the past still contributes.

These give different answers. In Section 14, two experiments look identical to a reader who collects all the data. Their best separate readerships still differ. In Section 9, a bit can be exceptionally easy to share and exceptionally hard to model in time.

## A relationship that survives replacement

Build a network by replacing each wire with two routes of two wires each, then do it again to every wire. After ten rounds, every path from one end to the other uses at least 1,024 wires. Pick any 1,023. They tell you exactly nothing about whether the endpoints agree. You could reverse every switch connected to the first endpoint by the chosen wires without changing any of their reports.

Now let each wire report perfectly with probability 90% and openly fail otherwise. A reader can work around a failure by using another route. There is a way of dividing the larger network among 32 readers such that **the probability of even one wrong answer in a million uses by all 32 readers together is below 0.00000335**. Section 7.4 derives this bound by combining the failure probabilities of smaller networks. The arithmetic is also [checked in Lean](lean/Records.lean).

The parts between the endpoints can be replaced at each use. To keep the same bit through time someone must supply a rule, for example feeding one reader's answer into the next system. The calculation gives the reliability of that rule. How such a rule might arise on its own is a different question.

## When the most widely read answers need more memory

Now each switch can flip on its own. If you know its position today, knowing its position yesterday adds nothing to predicting tomorrow. Statisticians call this the Markov property.

Suppose the readers can choose **any** question about the switches, as long as always guessing the same answer would leave a substantial chance of being wrong. Which question reaches the largest audience? One option is a parity. It asks whether an even or odd number of chosen signs are negative. A comparison of two signs is the simplest visible parity.

Make every wire into several parallel routes and put several links in each route. Call the number of routes $b$ and the length of a route $a$. Iterate this rule. With sufficiently informative measurements, independent switching and a suitable number of observations, there is a sharp distinction.

- If $a\le b^3$, the very widely shared answers can be approximated using a bounded set of early switches.
- If $a>b^3$, there are observation periods for which a majority vote over many comparisons reaches more readers than every parity by a factor that grows without bound. In this regime **every** answer reaching a fixed positive fraction of the optimum needs a growing number of possible hidden states as we demand greater accuracy.

In the second case the required observation times and error budgets satisfy $J=o(M)$ in Theorem 9.1(ii). The geometry alone is insufficient. The maximum possible growth exponent of the gain in $\log W$ is $(\alpha-3)/(\alpha+1)$ for $\alpha=\log_b a>3$. This gives no numerical guarantee for a particular finite device. Any finite network has a finite description if we keep track of all its switches.

Why might a majority remember? A win by one vote can turn into a loss more easily than a landslide. A single yes or no hides the margin. Earlier outcomes still carry clues about it.

The proof goes beyond this example. Widely shared variables in that regime must depend weakly on each single switch while retaining substantial sensitivity to changes across many switches. That combination forces many different rates at which correlations decay. Each extra rate adds an independent direction to a table of probabilities linking past events to future events. A model with a fixed number of hidden states has a fixed limit on the rank of that table. Eventually the two are incompatible.

For a majority of $n$ independent pair votes, with $n$ odd, the exact minimum is $n+1$ possible classical states. Yet a different exact generator can keep its average stored information bounded as $n$ grows, because many of its states are very rare. Counting possible states and measuring their average information answer different questions.

## A prediction you can check with three observations

Of the widely shared bits, choose one that is as correlated as possible with itself after one sufficiently long delay. Theorem 10.1 gives a surprising consequence. In the limit it determines the pattern of answers at **all** delays. The bit behaves like the sign of a normally distributed quantity that keeps a fraction of its previous value and adds fresh noise.

Choose the example where that fraction is one half. One-step agreement is two thirds. If only today's answer mattered, two-step agreement would be the probability of two repeats or two changes, $(2/3)^2+(1/3)^2=5/9$. The answer predicted by the full model differs.

| Question | Current answer alone | Limiting shared bit |
| --- | ---: | ---: |
| Does the next answer match this one? | 66.67% | 66.67% |
| Does the answer two steps later match? | 55.56% | **58.04%** |
| Will it repeat after a repeat? | 66.67% | **68.53%** |
| Will it repeat after a change? | 66.67% | **62.94%** |

The numbers follow from the specified mathematical model. The [three-observation check](tests/history_check.py) computes the last column by integrating all eight possible patterns. The table rules out the fitted two-state description in which the current answer is the entire state. The argument about arbitrary hidden memory needs the full rank proof in Section 9.

[Liu](https://doi.org/10.5281/zenodo.25314176) already obtained the correlation bound for even functions with individually negligible inputs and gave the same majority example. [Vasquez](https://doi.org/10.5281/zenodo.23113979) excludes a finite hidden Markov description of this particular limiting process. Theorem 9.1 asks a broader question about *every* sufficiently widely read answer in the specified regime, even when it predicts poorly at the chosen delay.

## How quantum physics enters

One part of the paper asks how much of a quantum superposition can be recovered when an environment records information about a label. A second question asks whether readers who share entanglement can use it to give the right classical answer together more often.

With a single hidden bit, [Jiang](https://doi.org/10.5281/zenodo.25136607) shows how one shared random threshold suffices for any number of readers. A pair of hidden bits has four possible answers and needs a different proof.

For two readers receiving independently corrupted copies of the same two-bit string, the best strategy is classical. This proves a specific [published conjecture](https://quantum-journal.org/papers/q-2025-04-15-1706/pdf/#page=12). The original authors obtained the classical value throughout and analytic bounds settling the quantum question outside a narrow interval from roughly 26.8% to 36.6% noise. Inside, they had numerical evidence. Theorem 15.2 supplies an exact proof. For a bit error probability of $2/7$, both readers repeating what they see succeeds about 26.03% of the time. Both saying **11** only on seeing **11**, and **00** otherwise, succeeds about 27.59% of the time. Entanglement cannot improve that figure. Section 16 gives a different experiment in which entanglement does help and a third reader makes the single-reader success rate unattainable.

## What might carry over

A molecular comparison can depend on handedness relative to a reference. A common reversal in the switch model shows why saying precisely what a detector compares matters. Real molecular interactions can also supply references absent from this network.

For a scientific claim about a collective variable, the useful questions are concrete. Which separate parts have access to it? Do they recover the correct value, or merely agree with each other? Can a prediction made from the variable alone be improved by its history? Do interventions that leave its value unchanged leave its future law unchanged as well?

For example, a repeated perceptual report could depend on an unreported margin. Comparing repeat probabilities after different histories can test a proposed model of that report. Several mechanisms can produce the same pattern. A report with memory does not, by itself, explain why anything is experienced.

The contribution is a way to separate these questions mathematically and a proof that, in one family of systems, every answer meeting a specified readership target can have an unavoidable memory cost. This is a constraint on which answers qualify. It does not say that adding readers changes the switches or creates memory. Establishing the same mechanism in nature would require a specific observation model and independent evidence.
