"""Exact arithmetic for sections 4.1 and 4.2. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

G = range(4)
one_third = F(1, 3)
middle = (0, 0, 0, 3)
identity = (0, 1, 2, 3)
constant = (0, 0, 0, 0)
answers = list(product(G, repeat=4))


def channel(p, x, a):
    k = (x ^ a).bit_count()
    return p**k * (1-p)**(2-k)


def no_signalling():
    p = F(2, 7)
    success = F(0)
    for a, b in product(G, repeat=2):
        ca, cb = set(G) - {3 ^ a}, set(G) - {3 ^ b}
        mass = {(x, x): one_third for x in ca & cb}
        if a != b:
            mass[b ^ 3, a ^ 3] = one_third
        assert sum(mass.values()) == 1 and min(mass.values()) >= 0
        for x in G:
            assert sum(mass.get((x, y), 0) for y in G) == one_third * (x in ca)
            assert sum(mass.get((y, x), 0) for y in G) == one_third * (x in cb)
            success += channel(p, x, a)*channel(p, x, b)*mass.get((x, x), 0)/4
    assert success == F(675, 2401) == (1-p*p)**2/3
    assert success - F(1325, 4802) == F(25, 4802)
    return success


def best_pair(rates, witness):
    # Build the joint law of (secret, observation A, observation B) directly.
    # Average only after multiplying the two channel terms at a common rate.
    law = {(x, a, b): sum(channel(p, x, a)*channel(p, x, b) for p in rates)/(4*len(rates))
           for x, a, b in product(G, repeat=3)}
    assert sum(law.values()) == 1
    den = 4*41472
    weights = {key: int(prob*den) for key, prob in law.items()}
    assert all(F(weights[key], den) == prob for key, prob in law.items())

    def score(f, g):
        return sum(weights[x, a, b] for a, x in enumerate(f)
                   for b, y in enumerate(g) if x == y)
    best = max(score(f, g) for f in answers for g in answers)
    assert score(witness, witness) == best
    return F(best, den)


def unannounced_rate():
    p, q = F(1, 4), F(1, 3)
    w = [sum(t**k * (1-t)**(4-k) for t in (p, q))/2 for k in range(5)]
    assert w == [F(i, 41472) for i in (10657, 4235, 1753, 755, 337)]
    a, b, c, d, e = w
    h = b+c-a/2
    assert h == F(1319, 82944) and c-h == F(27, 1024)
    assert a-2*c-4*d-e == F(1897, 20736)
    hidden = best_pair((p, q), middle)
    revealed = (best_pair((p,), identity)+best_pair((q,), constant))/2
    assert hidden == F(22633, 82944) == a+h
    assert revealed == F(145, 512) > hidden
    return hidden, revealed


if __name__ == '__main__':
    print('No-signalling success at 2/7 =', no_signalling())
    hidden, known = unannounced_rate()
    print('Classical optimum with rate hidden =', hidden)
    print('Classical optimum with rate revealed =', known)
