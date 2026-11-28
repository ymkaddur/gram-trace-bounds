"""Compare two exact evaluations of weighted prefix-reader energy."""

from fractions import Fraction
import json


def verify(size):
    values = [Fraction((index % 17) - 8, 1 + index % 5) for index in range(size)]
    weights = [Fraction(1, 4) if index % 13 == 0 else Fraction(1) for index in range(size)]
    explicit = [sum(values[: index + 1]) for index in range(size)]
    direct_energy = sum(weight * value ** 2 for weight, value in zip(weights, explicit))

    prefix = Fraction()
    pooled_energy = Fraction()
    for value, weight, reference in zip(values, weights, explicit):
        prefix += value
        if prefix != reference:
            raise ValueError("The pooled representation changed a reader")
        pooled_energy += weight * prefix ** 2
    if pooled_energy != direct_energy:
        raise ValueError("The two energy evaluations disagree")
    if any(explicit[i] - (explicit[i - 1] if i else 0) != values[i] for i in range(size)):
        raise ValueError("Successive differences failed to reconstruct the input")
    return {"size": size, "direct_accumulations": size * (size + 1) // 2,
            "pooled_accumulations": size, "weighted_squares": size, "energy": str(pooled_energy)}


if __name__ == "__main__":
    print(json.dumps([verify(size) for size in (0, 1, 8, 32, 128, 256)], indent=2))
