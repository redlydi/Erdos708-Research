#!/usr/bin/env python3
"""Exact finite checks of the terminal-prime construction, using Python 3 only."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, prod


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            for multiple in range(prime * prime, limit + 1, prime):
                sieve[multiple] = 0
    return [number for number in range(2, limit + 1) if sieve[number]]


def valuation(number, prime):
    exponent = 0
    while number % prime == 0:
        number //= prime
        exponent += 1
    return exponent


def profile(number, primes):
    value = 1
    for prime in primes:
        prime_power = prime ** valuation(number, prime)
        number //= prime_power
        value *= prime_power
    return value


def repair(window, selected, demand):
    selected = set(selected)
    for prime, exponent in demand.items():
        deficit = exponent - sum(valuation(number, prime) for number in selected)
        if deficit <= 0:
            continue
        start = window.start
        first = start + (-start % prime)
        for number in range(first, window.stop, prime):
            if number not in selected:
                selected.add(number)
                deficit -= valuation(number, prime)
                if deficit <= 0:
                    break
        assert deficit <= 0
    return selected


def convolved_counts(padded, group_size):
    one_copy = Counter(padded)
    counts = Counter({1: 1})
    for _ in range(group_size):
        next_counts = Counter()
        for left, left_count in counts.items():
            for right, right_count in one_copy.items():
                next_counts[left * right] += left_count * right_count
        counts = next_counts
    return counts


def augment_cofactors(window, occupied, padded, cutoff, group_size, depleted_profile=None):
    small_primes = primes_through(cutoff)
    full_counts = convolved_counts(padded, group_size)
    scale = Fraction(len(padded), group_size * len(padded) ** group_size)
    banks = defaultdict(list)
    for number in window:
        value = profile(number, small_primes)
        if value in full_counts and value > 1:
            banks[value].append(number)

    if depleted_profile is not None:
        occupied = occupied | set(banks[depleted_profile])

    selected = set()
    deficits = Counter()
    missing_mass = Fraction(0)
    max_load = Fraction(0)
    for value, count in full_counts.items():
        if value == 1:
            continue
        requested = scale * count
        bank = banks[value]
        assert requested <= len(bank)
        max_load = max(max_load, requested / len(bank))
        fresh = [number for number in bank if number not in occupied]
        take = min(len(fresh), -(-requested.numerator // requested.denominator))
        selected.update(fresh[:take])
        shortfall = max(Fraction(0), requested - take)
        missing_mass += shortfall
        for prime in small_primes:
            deficits[prime] += shortfall * valuation(value, prime)

    assert not (selected & occupied)
    assert len(selected) <= Fraction(len(padded), group_size) + len(full_counts)
    assert missing_mass <= len(occupied) * max_load

    demands = {prime: sum(valuation(value, prime) for value in padded)
               for prime in small_primes}
    for prime, demand in demands.items():
        requested_exponents = sum(
            scale * count * valuation(value, prime) for value, count in full_counts.items()
        )
        supplied = sum(valuation(number, prime) for number in selected)
        assert requested_exponents == demand
        assert demand - supplied <= deficits[prime]
    return occupied, selected, demands, missing_mass


def check_cofactors():
    size, cutoff, group_size = 10007, 7, 2
    primes = primes_through(size)
    sources = set(range(2, 45))
    terminal = {}
    for cofactor in (1, 2, 3, 4, 6, 7):
        usable = [prime for prime in primes if size // cutoff < prime <= size // cofactor]
        for prime in usable[-5:]:
            terminal[cofactor * prime] = (cofactor, prime)
    padded = [cofactor for cofactor, _ in terminal.values()] + [1] * len(sources)
    demands_residual = {prime: sum(valuation(a, prime) for a in sources)
                        for prime in primes_through(max(sources))}
    demands_terminal = Counter(prime for _, prime in terminal.values())
    assert max(terminal) == size

    for shift, depleted in ((0, None), (317, None), (10**60 + 117, 36)):
        window = range(shift + 1, shift + size + 1)
        base = repair(window, set(), demands_residual)
        base = repair(window, base, demands_terminal)
        occupied, extra, demands_cofactor, shortfall = augment_cofactors(
            window, base, padded, cutoff, group_size, depleted,
        )
        entire_demand = Counter(demands_residual)
        entire_demand.update(demands_terminal)
        entire_demand.update(demands_cofactor)
        before = occupied | extra
        position_deficit = sum(
            max(0, demand - sum(valuation(b, prime) for b in before))
            for prime, demand in entire_demand.items()
        )
        complete = repair(window, before, entire_demand)
        assert len(complete) <= len(before) + position_deficit
        assert all(sum(valuation(b, prime) for b in complete) >= demand
                   for prime, demand in entire_demand.items())
        if depleted is not None:
            assert shortfall > 0
        print(f"Cofactors | M={size}, shift={shift}, base={len(occupied)}, "
              f"new={len(extra)}, missing mass={shortfall}, final repairs={len(complete)-len(before)}")


def check_triangle_gap():
    size = 10007
    primes = set(primes_through(size))
    assert size in primes
    available = {prime for prime in primes if 3 * prime > size and 5 * prime < 2 * size}
    triples = []
    for left in sorted(available):
        if left not in available:
            continue
        for middle in sorted(available):
            right = 2 * middle - left
            if middle > left and right in available:
                triples.append((left, middle, right))
                available.difference_update((left, middle, right))
                break
        if len(triples) == 5:
            break
    assert len(triples) == 5

    congruences = {size: size}
    used_offsets = {size}
    group_offsets = []
    for left, middle, right in triples:
        for start in range(1, size - 2 * middle + 1):
            triangle = (start, start + left, start + 2 * middle)
            anchor_by_prime = {left: triangle[0], middle: triangle[0], right: triangle[1]}
            banks = [{b for b in range(1, size + 1) if (b - anchor) % prime == 0}
                     for prime, anchor in anchor_by_prime.items()]
            sites = set.union(*banks)
            if not sites & used_offsets:
                used_offsets.update(sites)
                congruences.update(anchor_by_prime)
                group_offsets.append((banks, triangle))
                break
        else:
            raise AssertionError("Could not place a disjoint group")

    modulus = prod(prime * prime for prime in congruences)
    shift = 0
    for prime, anchor in congruences.items():
        offsets = [b for b in range(1, size + 1) if (b - anchor) % prime == 0]
        prime_square = prime * prime
        residue = next((-anchor + lift * prime) % prime_square for lift in range(prime)
                       if all((-anchor + lift * prime + b) % prime_square for b in offsets))
        partial_modulus = modulus // prime_square
        shift += residue * partial_modulus * pow(partial_modulus, -1, prime_square)
    shift %= modulus

    charged_integral = {size}
    charged_fractional = {size: Fraction(1)}
    dual_value = Fraction(1)
    for (left, middle, right), (banks, triangle) in zip(triples, group_offsets):
        assert not set.intersection(*banks)
        for prime, expected_bank in zip((left, middle, right), banks):
            actual = {b for b in range(1, size + 1) if valuation(shift + b, prime)}
            assert actual == expected_bank
            assert max(valuation(shift + b, prime) for b in actual) == 1
        assert all(sum(b in bank for bank in banks) == 2 for b in triangle)
        charged_integral.update(triangle[:2])
        charged_fractional.update({b: Fraction(1, 2) for b in triangle})
        dual_value += Fraction(3, 2)

    for prime in congruences:
        assert sum(valuation(shift + b, prime) for b in charged_integral) >= 1
        assert sum(weight * valuation(shift + b, prime)
                   for b, weight in charged_fractional.items()) == 1
    assert sum(charged_fractional.values()) == dual_value
    assert len(charged_integral) == 2 * len(triples) + 1
    print(f"CRT | M={size}, n={len(congruences)}, tau={len(charged_integral)}, "
          f"fractional={dual_value}, gap={len(charged_integral)-dual_value}")


def check_concentrated_cofactor():
    prime, demand = 101, 1000
    size = prime * demand
    base = prime * prime
    extra = 0
    while base <= size:
        extra += size // base
        base *= prime
    assert extra == 9
    print(f"Concentrated cofactor | q={prime}, demand={demand}, lower bound={demand-extra}")


if __name__ == "__main__":
    check_cofactors()
    check_triangle_gap()
    check_concentrated_cofactor()
